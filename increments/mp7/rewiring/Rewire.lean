import BundleCompress
import SevenEdge5
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I Table Outcome face_range face)
open BinaryReduction.Rigidity (live)
open SignedPair (unanimous col)
open HallSparse (liveIn)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ} {F G : Kernel ι}
    {e : ι → Die n} {S : Finset (Fin n)}

def Resolves (e : ι → Die n) (S : Finset (Fin n)) (F G : Kernel ι) :=
  ∀ x y, 0<F x → 0<G y → ∀ i∈S, ∃ j, i∈(e j).val ∧ x j≠y j

open Classical in
def response (e : ι → Die n) (D : Decoder ι n) (F : Kernel ι) : Table n :=
  fun i u => if ∃ x, 0<F x ∧ ∀ j, ∀ h : i∈(e j).val, x j=D (e j) (u ⟨e j,h⟩) j
    then 1 else 0

lemma positive_row (D : Decoder ι n) (z : Roll (Die n)) (hz : 0<F (read e D z)) :
    unanimous (response e D F) S true z=1 := by
  classical
  apply Finset.prod_eq_one
  intro i _
  have h : ∃ x, 0<F x ∧ ∀ j, ∀ _h : i∈(e j).val, x j=D (e j) (z (e j)) j :=
    ⟨read e D z,hz,fun _ _ => rfl⟩
  simp only [response,if_pos h,face,↓reduceIte];rfl

lemma negative_row (he : Resolves e S F G) (D : Decoder ι n) (z : Roll (Die n))
    (hz : 0<G (read e D z)) : unanimous (response e D F) S false z=1 := by
  classical
  apply Finset.prod_eq_one
  intro i hi
  have h : ¬∃ x, 0<F x ∧ ∀ j, ∀ _h : i∈(e j).val, x j=D (e j) (z (e j)) j := by
    rintro ⟨x,hx,h⟩
    obtain ⟨j,hj,hn⟩ := he x _ hx hz i hi
    exact hn (h j hj)
  simp only [response,if_neg h,face,Bool.false_eq_true,↓reduceIte]
  norm_num

theorem rewire (p : Bias ι) (he : Resolves e S F G) (hF : ∀ z,F z≤1) (hG : ∀ z,G z≤1) :
    ∃ (q : Bias (Die n)) (t : Table n), live q⊆Finset.univ.image e ∧
      avg p F ≤ col q t S true ∧ avg p G ≤ col q t S false := by
  obtain ⟨q,D,hq,h1,h2⟩ := compress_all e p F G
  let t := response e D F
  have hn (b : Bool) (z : Outcome n) : 0≤unanimous t S b z :=
    Finset.prod_nonneg (fun _ _ => (face_range _ _).1)
  refine ⟨q,t,hq,h1.trans ?_,h2.trans ?_⟩
  · exact bound q (fun z => hF (read e D z)) (hn true) (fun z _ => positive_row D z)
  exact bound q (fun z => hG (read e D z)) (hn false) (fun z _ => negative_row he D z)

theorem realize (p : Bias ι) (he : Resolves e S F G) (hF : ∀ z,F z≤1) (hG : ∀ z,G z≤1)
    (a : I) (hn : n=S.card+2*k) :
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      (a:ℝ)^k * avg p F ≤ probAllHeads f ∧ (1-(a:ℝ))^k * avg p G ≤ probAllTails f := by
  obtain ⟨q,t,_,h1,h2⟩ := rewire p he hF hG
  obtain ⟨f,hf,hh,ht⟩ := SignedPair.realize q t a k hn
  exact ⟨f,hf,(mul_le_mul_of_nonneg_left h1 (pow_nonneg a.property.1 k)).trans_eq hh.symm,
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr a.property.2) k)).trans_eq ht.symm⟩

theorem seven_links (p : Bias ι) (he : Resolves e S F G) (hF : ∀ z,F z≤1) (hG : ∀ z,G z≤1)
    (a : I) (hn : n=S.card+2*k) (hs : S.card=5) (hsize : (Finset.univ.image e).card≤7)
    {w : ℝ} (hw : IsGreatest (groupPairsValues ((n-3)/2)) w) :
    min ((a:ℝ)^k * avg p F) ((1-(a:ℝ))^k * avg p G) ≤ w := by
  obtain ⟨q,t,hq,h1,h2⟩ := rewire p he hF hG
  have hu : (liveIn q S).card ≤ 7 :=
    (Finset.card_le_card ((Finset.filter_subset _ _).trans hq)).trans hsize
  have hh := min_le_min (mul_le_mul_of_nonneg_left h1 (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr a.property.2) k))
  by_contra! h
  have ho : Odd n := ⟨k+2,by omega⟩
  have hv := (SevenEdge5.five_liveIn_ge_eight ho (by omega) q t hn hs a hw (h.trans_le hh)).2.2
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
