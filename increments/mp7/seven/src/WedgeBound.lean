import WedgeOp
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
open Wedge
noncomputable section
variable {t : Tab} {p : Bias}

namespace Triangle
variable (r : Triangle)

lemma zero_path (t : Tab) (p : Bias) (b : Bool) : r.pathPart t p b (constLine 0) = 0 := by
  unfold pathPart along bern constLine
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),avg_const]

lemma row_total (ht : Admissible t) (p : Bias) (b : Bool) :
    r.pathSquare t p b =
      (sig p ht r.k r.f b).m * r.pathPart t p b flag +
      (sig p ht r.k r.f b).a * r.pathPart t p b (constLine 1) := by
  change avg p (fun z => r.pathPart t p b (responseAt t r.k r.f b z)) = _
  rw [status_sum p ht r.k r.f b (r.pathPart t p b),r.zero_path,mul_zero,add_zero,add_comm]

lemma row_limit (ht : Admissible t) (p : Bias) (b : Bool)
    (hs : 0 < (sig p ht r.i r.e b).mean) :
    colSq t p r.team b ≤
      (sig p ht r.k r.f b).m * (sig p ht r.i r.e b).yes (sig p ht r.j r.f b) +
      (sig p ht r.k r.f b).a * (sig p ht r.i r.e b).skip (sig p ht r.j r.f b) := by
  refine (r.col_to_path ht p b).trans ?_
  rw [r.row_total ht]
  exact add_le_add (mul_le_mul_of_nonneg_left (r.copy_bound ht p b hs) (sig _ _ _ _ _).hm)
    (mul_le_mul_of_nonneg_left (r.skip_bound ht p b hs) (sig _ _ _ _ _).ha)

theorem wedge_bound (ht : Admissible t) (p : Bias)
    (hs : (sig p ht r.i r.e true).Large) (hj : (sig p ht r.j r.f true).Large) :
    64 * lossSq t p r.team ≤ 16/27 := by
  have hpos (u : Signal) (h : u.Large) : 0 < u.mean := by
    linarith only [u.U_pos h,u.U_sub,u.cost_nn]
  have hp := r.row_limit ht p true (hpos _ hs)
  have hs' : (sig p ht r.i r.e (!true)).Large := by
    rw [sig_rev]
    exact Signal.large_rev _ hs
  have hq := r.row_limit ht p (!true) (hpos _ hs')
  rw [sig_rev,sig_rev,sig_rev] at hq
  change colSq t p r.team false ≤ _ at hq
  have h := mul_le_mul hp hq (ms_nn _ _) ((ms_nn _ _).trans hp)
  unfold lossSq
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 64)).trans
  rw [← mul_assoc]
  exact Signal.path_num _ _ hs hj (sig p ht r.k r.f true)

end Triangle

def person (t : Tab) (b : Bool) (i : Player) (z : Roll) := face b (output t i z)

def portion (t : Tab) (p : Bias) (b : Bool) (G : Team) (i : Player) (z : Roll) :=
  avg p (fun y => person t b i (patch (internal G) z y))

lemma portion_uses (t : Tab) (p : Bias) (b : Bool) (G : Team) (i : Player) :
    Uses (extAt G i) (portion t p b G i) := by
  intro x y h
  unfold portion
  congr 1
  funext z
  unfold person
  rw [output_ext h]

lemma subset_indep (p : Bias) (G S : Team) (hS : S ⊆ G)
    (F : Player → Kernel) (h : ∀ i ∈ G, Uses (extAt G i) (F i)) :
    avg p (fun z => ∏ i ∈ S, F i z) = ∏ i ∈ S, avg p (F i) := by
  induction S using Finset.induction_on with
  | empty => simp [avg_one]
  | @insert i S hi ih =>
    have hG : i ∈ G := hS (Finset.mem_insert_self _ _)
    have hsub : S ⊆ G := (Finset.subset_insert _ _).trans hS
    have hu : Uses (S.biUnion (extAt G)) (fun z => ∏ j ∈ S, F j z) := by
      intro z y he
      refine Finset.prod_congr rfl fun j hj => h j (hsub hj) z y ?_
      intro d hd
      exact he d (Finset.mem_biUnion.mpr ⟨j,hj,hd⟩)
    have hd : Disjoint (extAt G i) (S.biUnion (extAt G)) := by
      refine Finset.disjoint_left.mpr ?_
      intro d h1 h2
      obtain ⟨j,hj,hd⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (ext_disjoint hG (hsub hj) (by rintro rfl;exact hi hj)) h1 hd
    simp only [Finset.prod_insert hi]
    rw [(h i hG).indep hu hd,ih hsub]

lemma block_point (t : Tab) (p : Bias) (b : Bool) (G : Team) (z : Roll) :
    (block t p b G z)^2 ≤ ∏ i ∈ G, portion t p b G i z := by
  let F : Local 7 := fun i y => if i ∈ G then person t b i (patch (internal G) z y) else 1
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
        simp only [patch,h d.val d.property]
      · rfl
  have h1 (y : Roll) : (∏ i, F i y) = raw t b G (patch (internal G) z y) := by
    unfold F
    rw [← Finset.prod_filter]
    simp [raw,person]
  have h2 (i : Player) : avg p (F i) = if i ∈ G then portion t p b G i z else 1 := by
    by_cases hi : i ∈ G
    · simp [F,hi,portion]
    · simp [F,hi,avg_one]
  have h := finite_upper hF p
  unfold Upper allProb maxSq at h
  simp only [h1,h2] at h
  rw [← Finset.prod_filter] at h
  simpa [block] using h

lemma block_ms (t : Tab) (p : Bias) (b : Bool) (G : Team) :
    colSq t p G b ≤ ∏ i ∈ G, avg p (person t b i) := by
  refine (avg_mono p (block_point t p b G)).trans_eq ?_
  rw [subset_indep p G G (Finset.Subset.refl _) (portion t p b G) (fun i _ => portion_uses _ _ _ _ _)]
  exact Finset.prod_congr rfl fun i _ => patch_avg (internal G) p (person t b i)

lemma group_loss (t : Tab) (p : Bias) (G : Team) :
    lossSq t p G ≤ (1/4:ℝ)^G.card := by
  have h := mul_le_mul (block_ms t p true G) (block_ms t p false G)
    (ms_nn _ _) ((ms_nn _ _).trans (block_ms t p true G))
  refine h.trans ?_
  rw [← Finset.prod_mul_distrib,← Finset.prod_const]
  refine Finset.prod_le_prod ?_ ?_
  · exact fun i _ => mul_nonneg (avg_nonneg (fun _ => (face_range _ _).1) _)
      (avg_nonneg (fun _ => (face_range _ _).1) _)
  · intro i _
    have he : avg p (person t true i) + avg p (person t false i) = 1 := by
      have heq : person t false i = fun z => 1-person t true i z := rfl
      rw [heq,avg_compl]
      ring
    linarith only [congrArg (fun x : ℝ => x^2) he,
      sq_nonneg (avg p (person t true i)-avg p (person t false i))]

theorem score_group (t : Tab) (p : Bias) (G : Team) :
    (productScore p t)^2 ≤ 4^G.card * lossSq t p G := by
  let s : Split := ⟨G,Gᶜ,∅,Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_compl.mp h') h),Finset.disjoint_empty_right _,
    Finset.disjoint_empty_right _,by simp⟩
  have hh : (headPoly p t * tailPoly p t)^2 ≤ lossSq t p G * lossSq t p Gᶜ * lossSq t p ∅ :=
    split_product t p s
  have nn (S : Team) : 0 ≤ lossSq t p S := mul_nonneg (ms_nn _ _) (ms_nn _ _)
  have he := hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (group_loss t p Gᶜ) (nn G))
    (group_loss t p ∅) (nn ∅) (mul_nonneg (nn _) (by positivity)))
  simp only [Finset.card_empty,pow_zero,mul_one] at he
  have hc : G.card + Gᶜ.card = 7 := by rw [add_comm,Finset.card_compl_add_card];rfl
  have hw : (128:ℝ)^2 * (1/4:ℝ)^Gᶜ.card = 4^G.card := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_eq_iff (by positivity),← pow_add,hc]
    norm_num
  unfold productScore
  rw [mul_pow,← hw]
  linarith only [he]

theorem product_27 (ht : Admissible t) (p : Bias) :
    27 * (128 * (headPoly p t * tailPoly p t))^2 ≤ 16 := by
  change 27 * (productScore p t)^2 ≤ 16
  by_contra! h
  obtain ⟨r,hi,hj⟩ := high_path ht h
  have hh := r.wedge_bound ht p (hi.large ht h) (hj.large ht h)
  have he := score_group t p r.team
  have hc : r.team.card = 3 := by
    simp [Triangle.team,r.ij,r.jk,r.ki.symm]
  rw [hc] at he
  linarith only [h,hh,he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
