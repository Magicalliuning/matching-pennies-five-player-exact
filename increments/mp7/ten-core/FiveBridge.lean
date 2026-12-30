import FiveLayout
import BundleLift

/-! Transport the residual game to directedly separated supports on an
arbitrary injected list of dice. Randomized rows and all unused exterior
inputs are handled before replacing the win events by their projections. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
open BinaryReduction (I Outcome Table face face_range Admissible headPoly tailPoly)
open BinaryReduction.Rigidity (live difference)
open SignedPair (unanimous col)
open HallSparse (liveIn)
open Information (floorPay)
noncomputable section

variable {ι : Type} {n k : ℕ} {p : Die n → I} {t : Table n} {S : Finset (Fin n)}
  {a : I} {w : ℝ}

def Projection (e : ι → Die n) (p : Die n → I) (t : Table n) (b : Bool) (u : Roll ι) :=
  ∃ x : Outcome n, 0<BinaryReduction.mass p x ∧ 0<unanimous t Finset.univ b x ∧ x ∘ e = u

open Classical in
def proj (e : ι → Die n) (p : Die n → I) (t : Table n) (b : Bool) : Kernel ι :=
  fun u => if Projection e p t b u then 1 else 0

theorem proj_range (e : ι → Die n) (p : Die n → I) (t : Table n) (b : Bool) (z : Roll ι) :
    proj e p t b z ∈ Set.Icc (0:ℝ) 1 := by
  unfold proj
  split <;> simp

theorem proj_pos {e : ι → Die n} {b : Bool} {z : Roll ι} :
    Pos (proj e p t b) z ↔ Projection e p t b z := by
  unfold Pos proj
  split <;> simp_all

theorem projected_le [Fintype ι] [DecidableEq ι] {e : ι → Die n}
    (he : Function.Injective e) (p : Die n → I) (t : Table n) (b : Bool) :
    col p t Finset.univ b ≤ avg (p ∘ e) (proj e p t b) := by
  rw [←image_average e he p]
  apply bound p (H:=unanimous t Finset.univ b)
  · exact fun z => Finset.prod_le_one (fun _ _ => (face_range _ _).1)
      (fun _ _ => (face_range _ _).2)
  · exact fun z => (proj_range _ _ _ _ _).1
  intro z hz hv
  unfold proj
  exact if_pos ⟨z,hz,hv,rfl⟩

lemma witness_bit {x y : Outcome n} (ht : Admissible t)
    (h1 : 0<unanimous t Finset.univ true x)
    (h2 : 0<unanimous t Finset.univ false y) (i : Fin n) :
    ∃ d : Die n, i∈d.val ∧ Hit x y d := by
  have hh : t i (fun d => x d.val) = 1 := by
    refine (ht.2 _ _).resolve_left fun h0 => h1.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [face,h0])
  have hg : t i (fun d => y d.val) = 0 := by
    refine (ht.2 _ _).resolve_right fun h0 => h2.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [face,h0])
  by_contra! h
  have hm := @ht.1 i (fun d => x d.val) (fun d => y d.val) (by
    intro d
    change x d.val ≤ y d.val
    have hn := h d.val d.property
    unfold Hit at hn
    cases e : x d.val <;> cases f : y d.val <;> simp [e,f] at hn ⊢)
  rw [hh,hg] at hm
  exact (not_le_of_gt (by norm_num : (0:ℝ)<1)) hm

theorem directed_projection [Fintype ι] {e : ι → Die n} (ht : Admissible t)
    (hs : live p ⊆ Finset.univ.image e) :
    Each e (Pos (proj e p t true)) (Pos (proj e p t false)) := by
  intro u v hu hv i
  obtain ⟨x,hx,h1,rfl⟩ := proj_pos.mp hu
  obtain ⟨y,hy,h2,rfl⟩ := proj_pos.mp hv
  obtain ⟨d,hd,h3,h4⟩ := witness_bit ht h1 h2 i
  have hl := difference hx hy (d:=d) (by simp [h3,h4])
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hs hl)
  exact ⟨j,hd,h3,h4⟩

variable [Fintype ι] [DecidableEq ι]

def Supports (e : ι → Die 5) :=
  ∀ F G : Kernel ι, (∀ x, F x ≤ 1) → (∀ x, G x ≤ 1) →
    Each e (Pos F) (Pos G) → Cell.Safe F G

theorem weighted {e : ι → Die 5} (he : Function.Injective e) (hu : Supports e)
    {q : Die 5 → I} {u : Table 5} (ht : Admissible u)
    (hq : live q ⊆ Finset.univ.image e) (a : I)
    (hw : IsGreatest (groupPairsValues (k+1)) w) :
    min ((a:ℝ)^k * headPoly q u) ((1-(a:ℝ))^k * tailPoly q u) ≤ w := by
  have hs := hu _ _ (fun z => (proj_range _ _ _ _ z).2)
    (fun z => (proj_range _ _ _ _ z).2) (directed_projection ht hq) (q ∘ e) k a w hw
  exact (min_le_min (mul_le_mul_of_nonneg_left (projected_le he q u true) (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left (projected_le he q u false)
      (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans hs

theorem on_five {e : ι → Die 5} (he : Function.Injective e) (hu : Supports e)
    (hc : BinaryReduction.Sparse.Covers (Finset.univ.image e))
    (v : Fin 5 → Fin n) (hv : Function.Injective v) (hS : S=Finset.univ.image v)
    (hs : ∀ d∈liveIn p S, ∃ j, (e j).val.image v=d.val)
    (t : Table n) (a : I) (hw : IsGreatest (groupPairsValues (k+1)) w) :
    floorPay p t S k a ≤ w := by
  obtain ⟨q,u,ht,hq,h1,h2⟩ := SixEdge.reduce_to_binK p t v hv hS _ hc (by
    intro d hd
    obtain ⟨j,hj⟩ := hs d hd
    exact ⟨e j,Finset.mem_image_of_mem _ (Finset.mem_univ _),hj⟩)
  exact (min_le_min (mul_le_mul_of_nonneg_left h1 (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
      (weighted he hu ht hq a hw)

theorem layout_cover (L : Layout) :
    BinaryReduction.Sparse.Covers (Finset.univ.image L.edge) := by
  intro i
  have hpos : 0<L.deg i := by have := L.degree i;omega
  let j := L.pos i ⟨0,hpos⟩
  exact ⟨L.edge j,Finset.mem_image_of_mem _ (Finset.mem_univ _),
    ((L.seen i).2 j).mpr ⟨_,rfl⟩⟩

theorem layout_bound {L : Layout} (hi : Function.Injective L.edge) (hu : Universal L)
    (h : Fits p S L) (t : Table n) (a : I)
    (hw : IsGreatest (groupPairsValues (k+1)) w) :
    floorPay p t S k a ≤ w := by
  obtain ⟨v,hv,hs,hc⟩ := h
  exact on_five hi hu (layout_cover L) v hv hs hc t a hw

theorem reduce_eight (hu : Universal path ∧ Universal matching)
    (hs : S.card=5) (he : (liveIn p S).card≤8) (t : Table n) (a : I)
    (hw : IsGreatest (groupPairsValues (k+1)) w) :
    floorPay p t S k a ≤ w := by
  rcases classify hs he with h|h
  · exact layout_bound path_inj hu.1 h t a hw
  exact layout_bound matching_inj hu.2 h t a hw

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
