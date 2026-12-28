import PorchNear
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {r : Triangle} {p : Bias} {t : Tab} {w : ℝ} {b : Bool}
  {i j : Player} {X Y : Kernel} {S : Team}

def Sparse (r : Triangle) (X : Kernel) (j : Player) :=
  Uses (internal r.teamᶜ)ᶜ X ∧ Uses (star j)ᶜ X

lemma sparse_of {k : Player} (hk : k∈r.team) (hj : j∈r.team) (hne : k≠j)
    (hs : Uses (extAt r.team k) X) : Sparse r X j := by
  constructor
  · apply hs.weaken
    intro d hd
    exact Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp
      ((Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hd).2.1)) hk)
  apply hs.weaken
  intro d hd
  apply Finset.mem_compl.mpr
  intro h
  have h1 := (Finset.mem_filter.mp hd).2
  have h2 := (Finset.mem_filter.mp h).2
  apply h1.2
  rw [spoke_only hne h1.1 h2]
  simp [internal,spoke,hne,Finset.insert_subset_iff,hk,hj]

lemma outer_solo (hc : Frame r b t X Y) (p : Bias)
    (hj : i∈r.teamᶜ) :
    avg p (raw t (!b) (spoke r.j i).valᶜ) =
      (1-prob (p r.d) b*prob (p r.f) b)*back t p b (r.teamᶜ.erase i) -
      prob (p r.d) b*(1-prob (p r.f) b)*prob (p r.e) b*
        crossPay t p b (r.teamᶜ.erase i) X := by
  have hi : i≠r.i ∧ i≠r.j ∧ i≠r.k := by simpa [Triangle.team] using hj
  have eq : (spoke r.j i).valᶜ=insert r.i (insert r.k (r.teamᶜ.erase i)) := by
    ext u
    simp only [spoke,dif_pos hi.2.1.symm,Triangle.team,Finset.mem_compl,Finset.mem_insert,
      Finset.mem_erase,Finset.mem_singleton]
    by_cases h : u=r.i
    · subst u;simp [hi.1.symm,r.ij]
    by_cases h : u=r.k
    · subst u;simp [hi.2.2.symm,r.jk.symm]
    tauto
  let B := raw t (!b) (r.teamᶜ.erase i)
  let V := pair X B
  have hB : Independent r B := by
    intro d hd
    apply (raw_sees t (!b) (r.teamᶜ.erase i)).omit
    exact Finset.disjoint_left.mpr fun _ h0 h1 =>
      (Finset.mem_compl.mp (Finset.mem_erase.mp h0).2) ((Finset.mem_filter.mp hd).2 h1)
  have hV : Independent r V := (outer_ignore hc.left).mul hB
  have he (z : Roll) : raw t (!b) (spoke r.j i).valᶜ z = B z-arm r.d b (arm r.f b B) z-
      (arm r.d b (arm r.e b V) z-arm r.d b (arm r.f b (arm r.e b V)) z) := by
    rw [eq,raw,Finset.prod_insert (by simp [Triangle.team,r.ki.symm]),
      Finset.prod_insert (by simp [Triangle.team])]
    change person t (!b) r.i z * (person t (!b) r.k z*B z)=_
    rw [person_flip,person_flip,(hc.rows _).1,(hc.rows _).2.2]
    by_cases hd : z r.d=b <;> by_cases hf : z r.f=b <;> by_cases h0 : z r.e=b <;>
      simp [V,pair,arm,lamp,hd,hf,h0]
    ring
  rw [funext he,avg_sub,avg_sub,avg_sub,double _ _ _ hB,product3 r p b hV,
    product2 r p b r.in_team.1 r.in_team.2.1 r.distinct.1.symm hV]
  unfold V pair B back crossPay Soft.pay
  ring

lemma row_missing (t : Tab) (b : Bool) (p : Bias) (hi : i∈S)
    (hx : ∀ z, X z ∈ Set.Icc (0:ℝ) 1) :
    crossPay t p b (S.erase i) X-crossPay t p b S X ≤ back t p b (S.erase i)-back t p b S := by
  unfold crossPay Soft.pay back
  rw [←avg_sub,←avg_sub]
  apply avg_mono
  intro z
  rw [←mul_sub]
  apply mul_le_of_le_one_left _ (hx z).2
  apply sub_nonneg.mpr
  unfold raw
  rw [←Finset.mul_prod_erase S _ hi]
  exact mul_le_of_le_one_left (raw_nn _ _ _ _) (face_range _ _).2

lemma drop_right (hc : Frame r b t X Y) (hr : Full r b p t) (ht : Least p t (value 7) w)
    (hi : i∈r.teamᶜ) :
    let P := prob (p r.d) b
    let Q := prob (p r.f) b
    let R := prob (p r.e) b
    (1-P*Q-P*(1-Q)*R)*(back t p b (r.teamᶜ.erase i)-back t p b r.teamᶜ) ≤
      P*Q*(1-Q)*back t p b r.teamᶜ := by
  obtain ⟨hx,_,he⟩ := hc.pins hr ht
  have h0 := ht.side_bound (spoke r.j i) (!b)
  rw [side_inv,outer_solo hc p hi,mul_comm] at h0
  have h1 : 0 < 1-side w b := by rw [←side_inv];exact side_pos ht.weight _
  have h2 := (le_div_iff₀ h1).mpr h0
  rw [←he] at h2
  have h3 := row_missing t b p hi hc.gx.range
  let P := prob (p r.d) b
  let Q := prob (p r.f) b
  let R := prob (p r.e) b
  have hn : 0 ≤ P*(1-Q)*R := mul_nonneg (mul_nonneg (prob_live hr.ld b).1.le
    (sub_nonneg.mpr (prob_live hr.lf b).2.le)) (prob_live hr.le b).1.le
  dsimp only
  unfold P Q R at hn
  linarith only [h2,mul_le_mul_of_nonneg_left h3 hn,
    congrArg (fun a => prob (p r.d) b*(1-prob (p r.f) b)*a) hx]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
