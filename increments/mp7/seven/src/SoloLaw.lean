import SoloKeep
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w : ℝ} {b c : Bool} {i : Player}
  {X Y V : Kernel} {d e : Axis} {S : Team}

def pair (f g : Kernel) : Kernel := fun z => f z*g z
def arm (d : Axis) (b : Bool) (f : Kernel) : Kernel := fun z => lamp d b z*f z

lemma outer_ignore (h : Uses (extAt r.team i) X) :
    Independent r X := by
  intro a ha z y he
  exact h _ _ (fun u hu => he u (fun eq => (Finset.mem_filter.mp hu).2.2 (eq ▸ ha)))

lemma double (r : Triangle) (b : Bool) (p : Bias) (hv : Independent r V) :
    avg p (arm r.d b (arm r.f b V)) =
      prob (p r.d) b*prob (p r.f) b*avg p V := by
  have hi : Ignores (arm r.f b V) r.d := by
    intro z y he
    simp only [arm,lamp,he _ r.distinct.2.2,hv r.d r.in_team.1 z y he]
  change avg p (fun z => lamp r.d b z * arm r.f b V z)=_
  rw [pin_mass_eq,pin_relabel _ _ _ _ hi]
  change prob (p r.d) b * avg p (fun z => lamp r.f b z*V z)=_
  rw [pin_mass_eq,pin_relabel _ _ _ _ (hv _ r.in_team.2.2),mul_assoc]

lemma single (h : Ignores V d) (p : Bias) (b : Bool) :
    avg p (arm d b V)=prob (p d) b*avg p V := by
  change avg p (fun z => lamp d b z * V z)=_
  rw [pin_mass_eq,pin_relabel _ _ _ _ h]

lemma win_eq (r : Triangle) (t : Tab) (c : Bool) (z : Roll) :
    win t c z = (person t c r.i z * person t c r.j z * person t c r.k z) *
      raw t c r.teamᶜ z := by
  have he : win t c z=raw t c r.team z*raw t c r.teamᶜ z := by
    rw [raw,raw,←Finset.prod_union (Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_compl.mp hb) ha),Finset.union_compl]
    rfl
  have hh : raw t c r.team z=person t c r.i z*person t c r.j z*person t c r.k z := by
    unfold raw person
    rw [Triangle.team,Finset.prod_insert (by simp [r.ij,r.ki.symm]),
      Finset.prod_insert (by simp [r.jk]),Finset.prod_singleton,mul_assoc]
  exact he.trans (congrArg (fun a => a * raw t c r.teamᶜ z) hh)

lemma Canon.plus (hc : Canon r b t X Y) (p : Bias) :
    winMass t b p = prob (p r.d) b*prob (p r.f) b*Soft.pay t p b r.teamᶜ (pair X Y) := by
  let A := pair (pair X Y) (raw t b r.teamᶜ)
  have he (z : Roll) : win t b z=arm r.d b (arm r.f b A) z := by
    rw [win_eq r t,(hc.rows z).1,(hc.rows z).2.1,(hc.rows z).2.2]
    by_cases hd : z r.d=b <;> by_cases hf : z r.f=b <;> simp [A,pair,arm,lamp,hd,hf]
  have hA : Independent r A := ((outer_ignore hc.left).mul (outer_ignore hc.right)).mul
    (Independent.outside _ _ _)
  rw [winMass,funext he,double _ _ _ hA]
  rfl

lemma Canon.minus (hc : Canon r b t X Y) (p : Bias) :
    winMass t (!b) p =
      (1-prob (p r.d) b*prob (p r.f) b)*avg p (raw t (!b) r.teamᶜ)
      -prob (p r.d) b*(1-prob (p r.f) b)*Soft.pay t p (!b) r.teamᶜ X
      -prob (p r.f) b*(1-prob (p r.d) b)*Soft.pay t p (!b) r.teamᶜ Y := by
  let B := raw t (!b) r.teamᶜ
  let U := pair X B
  let V := pair Y B
  let both := fun (f : Kernel) => arm r.d b (arm r.f b f)
  have he (z : Roll) : win t (!b) z=B z-both B z-(arm r.d b U z-both U z)-
      (arm r.f b V z-both V z) := by
    rw [win_eq r t,person_flip,person_flip,person_flip,(hc.rows z).1,(hc.rows z).2.1,
      (hc.rows z).2.2]
    by_cases hd : z r.d=b <;> by_cases hf : z r.f=b <;>
      simp [B,U,V,both,pair,arm,lamp,hd,hf] <;> ring
  have hB : Independent r B := Independent.outside _ _ _
  have hU : Independent r U := (outer_ignore hc.left).mul hB
  have hV : Independent r V := (outer_ignore hc.right).mul hB
  rw [winMass,funext he,avg_sub,avg_sub,avg_sub,avg_sub,avg_sub]
  unfold both
  rw [double _ _ _ hB,double _ _ _ hU,double _ _ _ hV,
    single (hU _ r.in_team.1),single (hV _ r.in_team.2.2)]
  unfold U V pair B Soft.pay
  ring

lemma outside_one {d : Axis} (hd : d.valᶜ=insert i S) (hi : i ∉ S)
    (he : ∀ z, person t b i z=V z) (p : Bias) :
    avg p (raw t (!b) d.valᶜ)=avg p (raw t (!b) S)-avg p (pair V (raw t (!b) S)) := by
  rw [←avg_sub]
  apply congrArg (avg p)
  funext z
  rw [hd,raw,Finset.prod_insert hi]
  change person t (!b) i z * raw t (!b) S z=_
  rw [person_flip,he,pair,sub_mul,one_mul]

lemma Canon.omit_i (hc : Canon r b t X Y) (p : Bias) :
    avg p (raw t (!b) r.d.valᶜ)=avg p (raw t (!b) r.teamᶜ)-
      prob (p r.f) b*Soft.pay t p (!b) r.teamᶜ Y := by
  have hd : r.d.valᶜ=insert r.j r.teamᶜ := by
    ext i
    simp only [r.edges.1,Triangle.team,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
    by_cases h : i=r.j
    · subst i;simp [r.jk,r.ij.symm]
    tauto
  have hV : Independent r (pair Y (raw t (!b) r.teamᶜ)) :=
    (outer_ignore hc.right).mul (Independent.outside _ _ _)
  rw [outside_one hd (by simp [Triangle.team]) (fun z => (hc.rows z).2.1)]
  have hh := single (hV _ r.in_team.2.2) p b
  unfold arm pair at hh
  unfold pair Soft.pay
  simp only [mul_assoc]
  rw [hh]

lemma Canon.omit_j (hc : Canon r b t X Y) (p : Bias) :
    avg p (raw t (!b) r.f.valᶜ)=avg p (raw t (!b) r.teamᶜ)-
      prob (p r.d) b*Soft.pay t p (!b) r.teamᶜ X := by
  have hf : r.f.valᶜ=insert r.i r.teamᶜ := by
    ext i
    simp only [r.edges.2.2,Triangle.team,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
    by_cases h : i=r.i
    · subst i;simp [r.ij,r.ki.symm]
    tauto
  have hU : Independent r (pair X (raw t (!b) r.teamᶜ)) :=
    (outer_ignore hc.left).mul (Independent.outside _ _ _)
  rw [outside_one hf (by simp [Triangle.team]) (fun z => (hc.rows z).1)]
  have hh := single (hU _ r.in_team.1) p b
  unfold arm pair at hh
  unfold pair Soft.pay
  simp only [mul_assoc]
  rw [hh]

lemma Canon.omit_both (hc : Canon r b t X Y) (p : Bias) :
    avg p (raw t (!b) r.e.valᶜ)=
      (1-prob (p r.d) b*prob (p r.f) b)*avg p (raw t (!b) r.teamᶜ) := by
  have hB := Independent.outside t (!b) r
  rw [outside_one (Pool.decompose r) (by simp [Triangle.team]) (fun z => (hc.rows z).2.2)]
  rw [sub_mul,one_mul]
  have hh := double r b p hB
  unfold arm at hh
  unfold pair
  simp only [mul_assoc] at hh ⊢
  rw [hh]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
