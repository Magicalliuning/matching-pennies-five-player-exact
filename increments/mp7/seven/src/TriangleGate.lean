import Isolated

/-! A certificate of the *exact* bound for seven players. The certificate
concerns only the full-success events, not every individual local decision. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {b : Bool} {r : Triangle} {a c x : ℝ}

lemma full_geom {a b c : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    cr (a*b*c) ∈ Set.Icc (0:ℝ) 1 ∧ tailTri a b c ≤ triB (cr (a*b*c)) := by
  have h0 := ha.1
  have h1 := hb.1
  have h2 := hc.1
  have he := cr_cube (show 0 ≤ a*b*c by positivity)
  have hu : (cr (a*b*c)^2)^3 = (a*b)*(a*c)*(b*c) := by
    rw [← pow_mul, mul_comm (2:ℕ) 3,pow_mul,he]
    ring
  have hg := cube_amgm (by positivity) (by positivity) (by positivity) hu.le
  have hx := cr_nonneg (show 0 ≤ a*b*c by positivity)
  refine ⟨⟨hx,cube_le hx ?_⟩,?_⟩
  · rw [he,one_pow]
    exact mul_le_one₀ (mul_le_one₀ ha.2 h1 hb.2) h2 hc.2
  · unfold tailTri triB
    linarith only [hg,he]

namespace Triangle
variable (s : Triangle)

lemma in_team : s.d ∈ internal s.team ∧ s.e ∈ internal s.team ∧ s.f ∈ internal s.team := by
  simp only [internal,Finset.mem_filter,Finset.mem_univ,true_and]
  simp [s.edges.1,s.edges.2.1,s.edges.2.2,team,Finset.insert_subset_iff]

def allBits (b : Bool) (z : Roll) :=
  z s.d=b ∧ z s.e=b ∧ z s.f=b
def twoBits (b : Bool) (z : Roll) :=
  (z s.d=b ∨ z s.e=b) ∧ (z s.e=b ∨ z s.f=b) ∧ (z s.f=b ∨ z s.d=b)
def signal (b u : Bool) (z : Roll) :=
  event3 both both both u (dye b (z s.d)) (dye b (z s.e)) (dye b (z s.f))

lemma signal_nn (b u : Bool) (z : Roll) : 0 ≤ s.signal b u z := by
  have hc (w : Bool) : 0 ≤ colour u w := by cases u <;> cases w <;> norm_num [colour,flag]
  exact mul_nonneg (mul_nonneg (hc _) (hc _)) (hc _)

lemma signal_uses (b u : Bool) : Uses (internal s.team) (s.signal b u) := by
  intro x y he
  unfold signal
  rw [he s.d s.in_team.1,he s.e s.in_team.2.1,he s.f s.in_team.2.2]

lemma signal_law (p : Bias) (b u : Bool) :
    avg p (s.signal b u) =
      mass3 (prob (p s.d) b) (prob (p s.e) b) (prob (p s.f) b) both both both u :=
  law3_apply p s.distinct.1 s.distinct.2.1 s.distinct.2.2 b _

lemma signal_all (b : Bool) (z : Roll) (h : s.allBits b z) :
    s.signal b true z = 1 := by
  obtain ⟨hd,he,hf⟩ := h
  unfold signal
  rw [hd,he,hf]
  cases b <;> norm_num [event3,colour,flag,dye,both]

lemma signal_two (b : Bool) (z : Roll) (h : s.twoBits (!b) z) :
    s.signal b false z = 1 := by
  have he (x y : Bool) (hxy : x=(!b) ∨ y=(!b)) :
      colour false (both (dye b x) (dye b y)) = 1 := by
    rcases hxy with hxy|hxy
    · rw [hxy];cases b <;> simp [both,dye,colour,flag]
    · rw [hxy];cases b <;> simp [both,dye,colour,flag]
  unfold signal event3
  rw [he _ _ h.1,he _ _ h.2.1,he _ _ h.2.2,one_mul,one_mul]

def Certified (t : Tab) (p : Bias) (b : Bool) :=
  (∀ z, Wins t p b z → s.allBits b z) ∧
  (∀ z, Wins t p (!b) z → s.twoBits (!b) z)

end Triangle

theorem Triangle.Certified.bound (h : r.Certified t p b)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    min (headPoly p t) (tailPoly p t) ≤ headScore 2 x (pairBias x) := by
  have ha : Gate t p b r.team (r.signal b true) :=
    ⟨r.signal_uses _ _,r.signal_nn _ _,fun z hz hw => (r.signal_all b z (h.1 _ ⟨hz,hw⟩)).ge⟩
  have hc : Gate t p (!b) r.team (r.signal b false) :=
    ⟨r.signal_uses _ _,r.signal_nn _ _,fun z hz hw => (r.signal_two b z (h.2 _ ⟨hz,hw⟩)).ge⟩
  have h1 := ha.triple r.team_card
  have h2 := hc.triple r.team_card
  rw [r.signal_law,(cleanHT _ _ _).1] at h1
  rw [r.signal_law,(cleanHT _ _ _).2,rest_flip _ _ _ r.team_card] at h2
  let y := cr (prob (p r.d) b * prob (p r.e) b * prob (p r.f) b)
  let q := rest t p b r.team
  have hy := full_geom (prob_range (p r.d) b) (prob_range (p r.e) b) (prob_range (p r.f) b)
  have hq : q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨rest_nn _ _ _ _,sub_nonneg.mp (by
      unfold q
      rw [←rest_flip t p b r.team_card]
      exact rest_nn _ _ _ _)⟩
  have hu : winMass t b p ≤ headScore 2 y q := by
    unfold headScore y
    rw [cr_cube (mul_nonneg (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) (prob_nonneg _ _))]
    exact h1
  have hv : winMass t (!b) p ≤ tailScore 2 y q :=
    h2.trans (mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _))
  have hw := (min_le_min hu hv).trans
    (balanced_dominates (m:=2) (by decide) hx rfl ((balance hx).mp he) hy.1 hq)
  cases b
  · rw [min_comm];exact hw
  · exact hw

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
