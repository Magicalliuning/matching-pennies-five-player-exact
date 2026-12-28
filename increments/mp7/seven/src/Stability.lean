import TriCoordinates

/-! Conditional stability with all sixteen inter-group bits present.
Bad rows are measured before drawing the two signals internal to the
triangle that are visible to that particular player. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {b : Bool} {s : Split} {r : Triangle}

namespace Triangle

def errI (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :=
  avg p (fun z => loss (r.rowI t b z))
def errJ (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :=
  avg p (fun z => loss (r.rowJ t b z))
def errK (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :=
  avg p (fun z => loss (r.rowK t b z))

def InBand (r : Triangle) (p : Bias) (b : Bool) : Prop :=
  Band (prob (p r.d) b) ∧ Band (prob (p r.e) b) ∧ Band (prob (p r.f) b)

def Near (r : Triangle) (t : Tab) (p : Bias) (b : Bool) : Prop :=
  r.InBand p b ∧ r.errI t p b ≤ 1/20 ∧ r.errJ t p b ≤ 1/20 ∧ r.errK t p b ≤ 1/20

lemma loss_nn (F : Rule) : 0 ≤ loss F := by unfold loss; split <;> norm_num

lemma integrate_penalty (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :
    avg p (fun z => penalty (loss (r.rowI t b z)) (loss (r.rowJ t b z)) (loss (r.rowK t b z))) =
      penalty (r.errI t p b) (r.errJ t p b) (r.errK t p b) := by
  have hi : r.i ∈ r.team := by simp [team]
  have hj : r.j ∈ r.team := by simp [team]
  have hk : r.k ∈ r.team := by simp [team]
  exact avg_penalty p (r.row_uses t b r.i r.d r.e) (r.row_uses t b r.j r.e r.f)
    (r.row_uses t b r.k r.f r.d) (ext_disjoint hi hj r.ij)
    (ext_disjoint hj hk r.jk) (ext_disjoint hk hi r.ki)

def ref (r : Triangle) (p : Bias) (b : Bool) :=
  cr (prob (p r.d) b * prob (p r.e) b * prob (p r.f) b)

lemma integrated (ht : Admissible t) (h : r.InBand p b) :
    LTri (r.ref p b) * mt t p b r.team + RTri (r.ref p b) * mt t p (!b) r.team ≤
      penalty (r.errI t p b) (r.errJ t p b) (r.errK t p b) := by
  unfold mt
  rw [← avg_law,← integrate_penalty]
  apply avg_mono
  intro z
  change energy (r.ref p b) (block t p b r.team z) (block t p (!b) r.team z) ≤ _
  have hh := r.evaluate ht p b true z
  have hh' := r.evaluate ht p b false z
  rw [show dye b true=b by cases b <;> rfl] at hh
  rw [show dye b false=(!b) by cases b <;> rfl] at hh'
  rw [hh,hh']
  exact pays_all h.1 h.2.1 h.2.2 _ _ _

theorem criterion (ht : Admissible t) (h : r.InBand p b)
    (hp : penalty (r.errI t p b) (r.errJ t p b) (r.errK t p b) ≤ 1) :
    TrioOK t p b r.team := by
  have hx : Band (r.ref p b) := h.1.geom h.2.1 h.2.2
  exact trio_tangent (mt_nonneg _ _ _ _) (mt_nonneg _ _ _ _) (mt_le _ _ _ _) hx.open01
    ((hx.link _ _).mp ((integrated ht h).trans hp))

theorem Near.cert (h : r.Near t p b) (ht : Admissible t) : TrioOK t p b r.team :=
  criterion ht h.1 (small_penalty
    ⟨avg_nonneg (fun _ => loss_nn _) _,h.2.1⟩
    ⟨avg_nonneg (fun _ => loss_nn _) _,h.2.2.1⟩
    ⟨avg_nonneg (fun _ => loss_nn _) _,h.2.2.2⟩)

end Triangle

def NearPair (t : Tab) (p : Bias) (i j : Player) : Prop :=
  i ≠ j ∧ (p (spoke i j):ℝ) ∈ Set.Icc (9/20:ℝ) (11/20) ∧
  (∀ b, stubborn t p i (spoke i j) b ≤ 1/5) ∧
  (∀ b, stubborn t p j (spoke i j) b ≤ 1/5)

def NearBlocks (t : Tab) (p : Bias) : Prop :=
  ∃ (s : Split) (r : Triangle) (b : Bool) (i j k l : Player),
    s.first = r.team ∧ s.second = {i,j} ∧ s.third = {k,l} ∧
    r.Near t p b ∧ NearPair t p i j ∧ NearPair t p k l

lemma NearPair.cert {i j : Player} (h : NearPair t p i j) (ht : Admissible t) (b : Bool) :
    PairOK t p b {i,j} :=
  (paired_fifth h.1 h.2.1 h.2.2.1 h.2.2.2).cert ht b

theorem NearBlocks.filters (h : NearBlocks t p) (ht : Admissible t) :
    ∃ s b, FiltersPass t p s b := by
  obtain ⟨s,r,b,i,j,k,l,h1,h2,h3,hr,hu,hv⟩ := h
  refine ⟨s,b,?_⟩
  unfold FiltersPass
  rw [h1,h2,h3]
  exact ⟨hr.cert ht,hu.cert ht b,hv.cert ht b⟩

theorem stable_neighbourhood (ht : Admissible t) (h : NearBlocks t p)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    min (headPoly p t) (tailPoly p t) ≤ x^3 * (2*x^2/(1+x))^2 := by
  obtain ⟨s,b,hb⟩ := h.filters ht
  exact filters_bound hb hx he

theorem Survives.far {v w : ℝ} (h : Survives p t v w) : ¬ NearBlocks t p := by
  intro hn
  obtain ⟨s,b,hb⟩ := hn.filters h.1.1.1
  exact h.2.2.2.2.2 s b hb

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
