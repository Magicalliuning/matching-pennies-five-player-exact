import PairMid

/-! The third moments of every exterior arrow satisfy the sharp
two-colour inequality, as soon as the seven-player benchmark is met. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {r : Triangle} {G : Team} {w : ℝ}

def Tall (t : Tab) (p : Bias) : Prop :=
  3/4 * (1651/2000) < productScore p t

lemma Least.tall (h : Least p t (value 7) w) : Tall t p := by
  unfold Tall productScore
  rw [h.balancedH,h.balancedT]
  linarith only [necessary_product]

lemma Tall.size (h : Tall t p) : BenchmarkSize t p :=
  lt_trans (by norm_num : (619:ℝ)/1000 < 3/4*(1651/2000)) h

theorem chain_exterior (ht : Admissible t) (h : Tall t p)
    (hr : Chain p t r) (hd : Disjoint r.team G) :
    Four.tau < 4^G.card * lossSq t p G := by
  by_contra! hn
  have hu := (two_groups t p hd).trans
    (mul_le_mul (show 4^r.team.card*lossSq t p r.team ≤ 9/16 by
      rw [r.team_card,show (4:ℝ)^3=64 by norm_num]; exact Arrow.path_cap ht hr.1 hr.2)
      hn (mul_nonneg (by positivity) (loss_nn _ _ _)) (by norm_num))
  unfold Tall at h
  unfold Four.tau at hu
  linarith only [hu,pow_lt_pow_left₀ h (by norm_num) (by decide : 2 ≠ 0)]

lemma pre_moment {u v : Signal} (hp : u.p=v.p) (hl : Four.lo ≤ u.level)
    (hh : Four.tau < u.joined v) :
    cr (pairExpr u.p u.a v.a u.c v.c) + cr (pairExpr (1-u.p) u.c v.c u.a v.a) ≤ 1 := by
  have hg := u.band_both v hp (lt_trans (by norm_num [Four.target,Four.tau]) hh) hl
  exact u.mid_roots v hp hg.1.le hg.2.le hh

lemma moment_eqs (ht : Admissible t) (hij : i ≠ j) (p : Bias) (b : Bool) :
    mp t p b {i,j} =
      pairExpr (sig p ht i (spoke i j) b).p (sig p ht i (spoke i j) b).a
        (sig p ht j (spoke i j) b).a (sig p ht i (spoke i j) b).c
        (sig p ht j (spoke i j) b).c := mp_formula hij ht p b

lemma mid_outer (ht : Admissible t) (ha : Arrow p t i j)
    (hh : Four.tau < 16*lossSq t p {i,j}) :
    cr (mp t p true {i,j}) + cr (mp t p (!true) {i,j}) ≤ 1 := by
  rw [sq_pair ha.1 ht,spoke_symm ha.1] at hh
  have hl := ha.2
  rw [dose_level p ht] at hl
  rw [moment_eqs ht ha.1 p true,moment_eqs ht ha.1 p (!true),sig_rev,sig_rev]
  exact pre_moment rfl hl hh

lemma pair_moment_of_arrow (ht : Admissible t) (ha : Arrow p t i j)
    (hh : Four.tau < 16*lossSq t p {i,j}) (b : Bool) :
    PairOK t p b {i,j} := by
  have hx := mid_outer ht ha hh
  cases b
  · unfold PairOK
    rw [add_comm]
    exact hx
  · exact hx

theorem outside_moment (ht : Admissible t) (h : Tall t p)
    (hr : Chain p t r) (hd : Disjoint r.team ({i,j} : Team))
    (ha : Arrow p t i j) (b : Bool) : PairOK t p b {i,j} := by
  have he := chain_exterior ht h hr hd
  rw [show ({i,j} : Team).card=2 by simp [ha.1],show (4:ℝ)^2=16 by norm_num] at he
  exact pair_moment_of_arrow ht ha he b

def Carries (p : Bias) (t : Tab) (G : Team) : Prop :=
  ∃ i j, G = {i,j} ∧ Arrow p t i j

theorem chain_filters (ht : Admissible t) (h : Tall t p)
    (hr : Chain p t r) (s : Split) (hf : s.first=r.team)
    (h2 : Carries p t s.second) (h3 : Carries p t s.third)
    {b : Bool} (hc : TrioOK t p b r.team) :
    FiltersPass t p s b := by
  obtain ⟨i,j,hij,ha⟩ := h2
  obtain ⟨k,l,hkl,hb⟩ := h3
  obtain ⟨F,G,L,hFG,hFL,_,_⟩ := s
  change F=r.team at hf
  change G={i,j} at hij
  change L={k,l} at hkl
  change TrioOK t p b F ∧ PairOK t p b G ∧ PairOK t p b L
  subst F G L
  exact ⟨hc,outside_moment ht h hr hFG ha b,outside_moment ht h hr hFL hb b⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
