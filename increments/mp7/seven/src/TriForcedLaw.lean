import TriForced
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w : ℝ} {b : Bool} {X Y V : Kernel} {d e a : Axis}

lemma product2 (r : Triangle) (p : Bias) (b : Bool) (hd : d ∈ internal r.team)
    (he : e ∈ internal r.team) (h : e≠d) (hf : Independent r V) :
    avg p (arm d b (arm e b V))=prob (p d) b * prob (p e) b * avg p V := by
  have hg : Ignores (arm e b V) d := by
    intro z y heq
    simp only [arm,lamp,heq _ h,hf _ hd z y heq]
  rw [single hg,single (hf _ he),mul_assoc]

lemma product3 (r : Triangle) (p : Bias) (b : Bool) (hf : Independent r V) :
    avg p (arm r.d b (arm r.f b (arm r.e b V))) =
      prob (p r.d) b*prob (p r.f) b*prob (p r.e) b*avg p V := by
  have hg : Ignores (arm r.f b (arm r.e b V)) r.d := by
    intro z y heq
    simp only [arm,lamp,heq _ r.distinct.2.2,heq _ r.distinct.1.symm,hf _ r.in_team.1 z y heq]
  rw [single hg,product2 r p b r.in_team.2.2 r.in_team.2.1 r.distinct.2.1 hf]
  ring

lemma Frame.plus (hc : Frame r b t X Y) (p : Bias) :
    winMass t b p=prob (p r.d) b*prob (p r.f) b*prob (p r.e) b*
      head t p b r.teamᶜ X Y := by
  let A := pair (pair X Y) (raw t b r.teamᶜ)
  have he (z : Roll) : win t b z=arm r.d b (arm r.f b (arm r.e b A)) z := by
    rw [Solo.win_eq r t,(hc.rows z).1,(hc.rows z).2.1,(hc.rows z).2.2]
    by_cases hd : z r.d=b <;> by_cases hf : z r.f=b <;> by_cases hh : z r.e=b <;>
      simp [A,pair,arm,lamp,hd,hf,hh]
  have hA : Independent r A := ((outer_ignore hc.left).mul (outer_ignore hc.right)).mul
    (Independent.outside _ _ _)
  rw [winMass,funext he,product3 r _ _ hA]
  rfl

lemma Frame.minus (hc : Frame r b t X Y) (p : Bias) :
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    let z := prob (p r.e) b
    winMass t (!b) p = (1-x*y)*back t p b r.teamᶜ -
      x*(1-y)*z*crossPay t p b r.teamᶜ X - y*(1-x)*z*crossPay t p b r.teamᶜ Y := by
  let B := raw t (!b) r.teamᶜ
  let U := pair X B
  let V := pair Y B
  let both := fun (f : Kernel) => arm r.d b (arm r.f b f)
  have he (z : Roll) : win t (!b) z=B z-both B z-
      (arm r.d b (arm r.e b U) z-both (arm r.e b U) z)-
      (arm r.f b (arm r.e b V) z-both (arm r.e b V) z) := by
    rw [Solo.win_eq r t,person_flip,person_flip,person_flip,(hc.rows z).1,(hc.rows z).2.1,
      (hc.rows z).2.2]
    by_cases hd : z r.d=b <;> by_cases hf : z r.f=b <;> by_cases he' : z r.e=b <;>
      simp [B,U,V,both,pair,arm,lamp,hd,hf,he'] <;> ring
  have hB : Independent r B := Independent.outside _ _ _
  have hU : Independent r U := (outer_ignore hc.left).mul hB
  have hV : Independent r V := (outer_ignore hc.right).mul hB
  dsimp only
  rw [winMass,funext he,avg_sub,avg_sub,avg_sub,avg_sub,avg_sub]
  unfold both
  rw [double _ _ _ hB,product3 r p b hU,product3 r p b hV,
    product2 r p b r.in_team.1 r.in_team.2.1 r.distinct.1.symm hU,
    product2 r p b r.in_team.2.2 r.in_team.2.1 r.distinct.2.1 hV]
  unfold U V pair B crossPay back Soft.pay
  ring

lemma Frame.independent (hc : Frame r b t X Y) (p : Bias) :
    avg p (pair X Y)=avg p X*avg p Y :=
  hc.left.indep hc.right (ext_disjoint (by simp [Triangle.team]) (by simp [Triangle.team]) r.ij) p

lemma Frame.private (hc : Frame r b t X Y) :
    Uses (internal r.teamᶜ)ᶜ X ∧ Uses (internal r.teamᶜ)ᶜ Y := by
  have he (i : Player) (hi : i ∈ r.team) : extAt r.team i ⊆ (internal r.teamᶜ)ᶜ := by
    intro d hd
    apply Finset.mem_compl.mpr
    intro h
    exact (Finset.mem_compl.mp ((Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hd).2.1)) hi
  exact ⟨hc.left.weaken (he _ (by simp [Triangle.team])),
    hc.right.weaken (he _ (by simp [Triangle.team]))⟩

lemma Frame.cross (hc : Frame r b t X Y) (ht : Admissible t) (p : Bias) :
    crossPay t p b r.teamᶜ (pair X Y) ≤ avg p X*crossPay t p b r.teamᶜ Y ∧
    crossPay t p b r.teamᶜ (pair X Y) ≤ avg p Y*crossPay t p b r.teamᶜ X := by
  have hs := ext_disjoint (G:=r.team) (by simp [Triangle.team]) (by simp [Triangle.team]) r.ij
  constructor
  · exact conditional hc.gx (fun z => (hc.gy.range z).1)
      (raw_falls ht _ _) hc.left hc.right hs p
  rw [show pair X Y=pair Y X by funext z;exact mul_comm _ _]
  exact conditional hc.gy (fun z => (hc.gx.range z).1)
    (raw_falls ht _ _) hc.right hc.left hs.symm p

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
