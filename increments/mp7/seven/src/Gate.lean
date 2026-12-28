import PairOutside

/-! A necessary event on internal signals can be charged at its
first moment even if all players of the complement interact. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {b : Bool} {G : Team} {g : Kernel} {r : Triangle}

lemma avg_support_le {f g : Kernel}
    (h : ∀ z, 0 < mass p z → f z ≤ g z) : avg p f ≤ avg p g := by
  apply Finset.sum_le_sum
  intro z _
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [←hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h _ hz) hz.le

lemma group_first (t : Tab) (p : Bias) (b : Bool) (G : Team) :
    (avg p (raw t b G))^2 ≤ ∏ i ∈ G, avg p (person t b i) := by
  let F : Local 7 := fun i y => if i ∈ G then person t b i y else 1
  have hF : Valid F := by
    constructor
    · intro i y
      dsimp only [F]
      split
      · exact face_range _ _
      · exact ⟨zero_le_one,le_rfl⟩
    · intro i y u h
      dsimp only [F]
      split
      · unfold person output
        congr 2
        funext d
        exact h d.val d.property
      · rfl
  have h1 (y : Roll) : (∏ i, F i y) = raw t b G y := by
    unfold F
    rw [← Finset.prod_filter]
    simp [raw,person]
  have h2 (i : Player) : avg p (F i) = if i ∈ G then avg p (person t b i) else 1 := by
    by_cases hi : i ∈ G
    · simp [F,hi]
    · simp [F,hi,avg_one]
  have h := finite_upper hF p
  unfold Upper allProb maxSq at h
  simp only [h1,h2] at h
  rw [← Finset.prod_filter] at h
  simpa using h

structure Gate (t : Tab) (p : Bias) (b : Bool) (G : Team) (g : Kernel) : Prop where
  uses : Uses (internal G) g
  nn : ∀ z, 0 ≤ g z
  needed : ∀ z, 0 < mass p z → 0 < win t b z → 1 ≤ g z

lemma Gate.first (h : Gate t p b G g) :
    winMass t b p ≤ avg p g * avg p (raw t b Gᶜ) := by
  have hw : winMass t b p ≤ avg p (fun z => g z * raw t b Gᶜ z) := by
    apply avg_support_le
    intro z hz
    have h0 : 0 ≤ raw t b Gᶜ z := Finset.prod_nonneg fun _ _ => (face_range _ _).1
    rcases le_or_gt (win t b z) 0 with hh|hh
    · exact hh.trans (mul_nonneg (h.nn z) h0)
    have he : win t b z = raw t b G z * raw t b Gᶜ z := by
      unfold win raw
      rw [←Finset.prod_union (Finset.disjoint_left.mpr (by
        intro i hi hj;exact (Finset.mem_compl.mp hj) hi) : Disjoint G Gᶜ),Finset.union_compl]
    rw [he]
    exact mul_le_mul_of_nonneg_right
      ((Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)).trans
        (h.needed z hz hh)) h0
  have hd : Disjoint G Gᶜ :=
    Finset.disjoint_left.mpr (fun _ hu hv => (Finset.mem_compl.mp hv) hu)
  refine hw.trans_eq ?_
  rw [← patch_avg (internal G) p (fun z => g z * raw t b Gᶜ z)]
  have he (x y : Roll) : g (patch (internal G) x y) = g y :=
    h.uses _ _ (fun d hd => by simp [patch,hd])
  simp only [he,(raw_sees t b Gᶜ).on_patch hd,avg_right,avg_left]

lemma four_amgm {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*(b*(c*d)) ≤ (((a+(b+(c+d)))/4)^2)^2 := by
  have hu := mul_le_mul (first_pairs (a:=a) (u:=b)) (first_pairs (a:=c) (u:=d))
    (mul_nonneg hc hd) (sq_nonneg _)
  have hv := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ (a+b)/2 by positivity)
    (show 0 ≤ (c+d)/2 by positivity)) first_pairs 2
  rw [mul_pow] at hv
  linarith only [hu,hv]

lemma prod_four {S : Team} (hS : S.card=4) {f : Player → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∏ i ∈ S, f i ≤ (((∑ i ∈ S, f i)/4)^2)^2 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h1 : (S.erase i).card=3 := by rw [Finset.card_erase_of_mem hi,hS]
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i).card)
  have h2 : ((S.erase i).erase j).card=2 := by rw [Finset.card_erase_of_mem hj,h1]
  obtain ⟨k,l,hkl,he⟩ := Finset.card_eq_two.mp h2
  rw [←Finset.mul_prod_erase S f hi,←Finset.add_sum_erase S f hi,
    ←Finset.mul_prod_erase (S.erase i) f hj,←Finset.add_sum_erase (S.erase i) f hj,he,
    Finset.prod_insert (by simp [hkl]),Finset.sum_insert (by simp [hkl]),
    Finset.prod_singleton,Finset.sum_singleton]
  exact four_amgm (hf _) (hf _) (hf _) (hf _)

def rest (t : Tab) (p : Bias) (b : Bool) (G : Team) :=
  (∑ i ∈ Gᶜ, avg p (person t b i))/4

lemma rest_nn (t : Tab) (p : Bias) (b : Bool) (G : Team) : 0 ≤ rest t p b G :=
  div_nonneg (Finset.sum_nonneg fun _ _ => avg_nonneg (fun _ => (face_range _ _).1) _) (by norm_num)

lemma rest_flip (t : Tab) (p : Bias) (b : Bool) (hG : G.card=3) :
    rest t p (!b) G = 1-rest t p b G := by
  have hc : Gᶜ.card = 4 := by rw [Finset.card_compl,hG];rfl
  have he (i : Player) : avg p (person t (!b) i) + avg p (person t b i) = 1 := by
    rw [← avg_add]
    have hx : (fun z => person t (!b) i z + person t b i z) = fun _ => (1:ℝ) := by
      funext z
      cases b <;> simp [person,face]
    rw [hx,avg_one]
  unfold rest
  rw [eq_sub_iff_add_eq,←add_div,←Finset.sum_add_distrib]
  simp only [he,Finset.sum_const,nsmul_eq_mul,hc]
  norm_num

theorem Gate.triple (h : Gate t p b G g) (hG : G.card=3) :
    winMass t b p ≤ avg p g * rest t p b G ^ 2 := by
  have hc : Gᶜ.card=4 := by rw [Finset.card_compl,hG];rfl
  exact h.first.trans (mul_le_mul_of_nonneg_left
    (le_of_sq_le_sq ((group_first t p b _).trans
       (prod_four hc (fun _ => avg_nonneg (fun _ => (face_range _ _).1) _))) (sq_nonneg _))
    (avg_nonneg h.nn _))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
