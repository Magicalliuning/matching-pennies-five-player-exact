import BundleTests
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I Table Outcome face_range)
open BinaryReduction.Rigidity (prob)
open SignedPair (unanimous col)
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {n k : ℕ} {p : Die n → I} {t : Table n} {S : Finset (Fin n)}

omit [DecidableEq ι] in
lemma fibre (e : ι → κ) (he : Function.Injective e) (p : Bias κ) (z : Roll ι) :
    ∑ x : Roll κ, (if x ∘ e = z then mass p x else 0) = mass (p ∘ e) z := by
  classical
  let F (d : κ) (b : Bool) :=
    if h : ∃ i, e i=d then (if b=z h.choose then prob (p d) b else 0) else prob (p d) b
  have hf (i : ι) (b : Bool) : F (e i) b=if b=z i then prob (p (e i)) b else 0 := by
    have h : ∃ j, e j=e i := ⟨i,rfl⟩
    have hi : h.choose=i := he h.choose_spec
    simp only [F,dif_pos h,hi]
  have hx (x : Roll κ) :
      (if x ∘ e=z then mass p x else 0) = ∏ d : κ, F d (x d) := by
    split
    · next h =>
      apply Finset.prod_congr rfl
      intro d _
      by_cases ht : ∃ i, e i=d
      · obtain ⟨i,rfl⟩ := ht
        rw [hf,if_pos (show x (e i)=z i from congrFun h i)]
      simp only [F,dif_neg ht]
    next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ (e i))
        (by rw [hf,if_neg (show x (e i)≠z i from hi)])).symm
  rw [Finset.sum_congr rfl (fun x _ => hx x),← Fintype.prod_sum F]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)) (by
    intro d _ hd
    have hn : ¬∃ i, e i=d := fun h => hd (Finset.mem_image.mpr
      ⟨h.choose,Finset.mem_univ _,h.choose_spec⟩)
    simp [F,hn,prob])]
  rw [Finset.prod_image he.injOn]
  apply Finset.prod_congr rfl
  intro i _
  simp [hf]

lemma image_average (e : ι → κ) (he : Function.Injective e) (p : Bias κ) (H : Kernel ι) :
    avg p (fun z => H (z ∘ e)) = avg (p ∘ e) H := by
  classical
  unfold avg
  conv_rhs => simp only [← fibre e he p,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun (z : Roll ι) (x : Roll κ) => (if x ∘ e=z then mass p x else 0)*H z)]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

namespace Eight
def Includes (p : Die n → I) (t : Table n) (S : Finset (Fin n))
    (e : Fin 8 → Die n) (G : List Gate) :=
  ∀ b z, 0<BinaryReduction.mass p z → 0<unanimous t S b z → allBits G b (z ∘ e)=true

theorem lifted {e : Fin 8 → Die n} {G : List Gate} (he : Function.Injective e)
    (hg : Includes p t S e G) (hb : Bounded G) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues (k+1)) w) :
    Information.floorPay p t S k a ≤ w := by
  have hh (b : Bool) : col p t S b ≤ avg (p ∘ e) (event G b) := by
    rw [←image_average e he p]
    apply bound p (H:=unanimous t S b)
    · intro z
      exact Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)
    · exact fun z => (good G b (z ∘ e)).1
    intro z hz hu
    exact if_pos (hg b z hz hu)
  exact (min_le_min (mul_le_mul_of_nonneg_left (hh true) (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left (hh false) (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
      (hb (p ∘ e) k a w hw)

theorem seven_cases {e : Fin 8 → Die n} {G : List Gate} (he : Function.Injective e)
    (hg : Includes p t S e G) (hc : G∈[p144,p181,p206,p217,p266,p398,m497])
    (a : I) {w : ℝ} (hn : n=S.card+2*k) (hs : S.card=5)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w) :
    Information.floorPay p t S k a ≤ w := by
  rw [show (n-3)/2=k+1 by omega] at hw
  exact lifted he hg (seven_tests G hc) a hw
end Eight

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
