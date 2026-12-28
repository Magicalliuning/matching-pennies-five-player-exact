import ForcedCost
/-! The endpoints of two adjacent degree-two vertices must close
up a triangle in a least extremizer. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {b : Bool} {r : Arms} {d e : Axis}

lemma CrossPair.swap (h : CrossPair t p d e) : CrossPair t p e d :=
  fun x y hx hy => (h x y hx hy).symm

lemma not_both (h : Least p t (value 7) w) (hd : d ∈ live p)
    (hne : e ≠ d) (hi : ¬ Disjoint e.val d.val)
    (hb : Forces t p e b) : ¬ Forces t p e (!b) := by
  intro ha
  have hh : Decodes t p e := by
    intro a
    cases b <;> cases a
    · exact hb
    · exact ha
    · exact ha
    · exact hb
  exact hi ((hh.isolated h).2 _ hd hne)

lemma CrossPair.common (hc : CrossPair t p d e) (h : Least p t (value 7) w)
    (hd : d ∈ live p) (he : e ∈ live p) (hne : d ≠ e) (hi : ¬Disjoint d.val e.val) :
    ∃ b, Forces t p d b ∧ Forces t p e b := by
  rcases hc.sides with ⟨hdp|hem,hep|hdm⟩
  · exact ⟨true,hdp,hep⟩
  · exact (not_both h he hne hi hdp hdm).elim
  · exact (not_both h hd hne.symm (fun hh => hi hh.symm) hep hem).elim
  · exact ⟨false,hdm,hem⟩

namespace Arms
variable (s : Arms)
def rev : Arms where
  d := s.f
  e := s.e
  f := s.d
  g := s.g
  de := s.ef.symm
  ef := s.de.symm
  df := s.df.symm
  ext := fun i he hg => (s.ext i he hg).symm

def Active (p : Bias) :=
  s.d ∈ live p ∧ s.e ∈ live p ∧ s.f ∈ live p ∧
  ¬ Disjoint s.d.val s.e.val ∧ ¬ Disjoint s.e.val s.f.val

lemma rev_active (h : s.Active p) : s.rev.Active p :=
  ⟨h.2.2.1,h.2.1,h.1,fun hh => h.2.2.2.2 hh.symm,fun hh => h.2.2.2.1 hh.symm⟩

theorem spill_pos (ha : s.Active p) (h : Least p t (value 7) w)
    (hn : ∀ z, Wins t p b z → s.need b z)
    (hxz : prob (p s.d) b ≤ prob (p s.f) b) :
    ∃ z, Wins t p (!b) z ∧ s.spill b z := by
  obtain ⟨x,hx,hd⟩ := opposite_seen (d:=s.d) h (fun z hz => (hn z hz).1)
    ha.2.1 s.de ha.2.2.2.1
  obtain ⟨y,hy,hf⟩ := opposite_seen (d:=s.f) h (fun z hz => (hn z hz).2.2)
    ha.2.1 s.ef.symm (fun hh => ha.2.2.2.2 hh.symm)
  have hv := s.joint_pos h.admissible hx hy hd hf
  have hh : 0 < s.rebate t p b := lt_of_lt_of_le
    (mul_pos (mul_pos (mul_pos (prob_live ha.1 b).1 (prob_live ha.2.1 b).1)
      (sub_pos.mpr (prob_live ha.2.2.1 b).2)) hv) (s.lower_rebate h hn hxz)
  unfold rebate at hh
  obtain ⟨z,hz,he⟩ := avg_pos hh
  split at he
  · next hg => exact ⟨z,⟨hz,he⟩,hg⟩
  · exact (lt_irrefl _ he).elim

theorem path_restriction (ha : s.Active p) (h : Least p t (value 7) w)
    (hn : ∀ z, Wins t p b z → s.need b z) :
    side w b ≤ prob (p s.e) b * max (prob (p s.d) b) (prob (p s.f) b) ∧
    ∃ z, Wins t p (!b) z ∧ s.spill b z := by
  rcases le_total (prob (p s.d) b) (prob (p s.f) b) with hx|hx
  · rw [max_eq_right hx]
    exact ⟨s.force_cost h ha.2.1 hn hx,s.spill_pos ha h hn hx⟩
  · rw [max_eq_left hx]
    have hh (z : Roll) (hz : Wins t p b z) : s.rev.need b z :=
      ⟨(hn z hz).2.2,(hn z hz).2.1,(hn z hz).1⟩
    obtain ⟨z,hz,ht,hu⟩ := s.rev.spill_pos (s.rev_active ha) h hh hx
    exact ⟨s.rev.force_cost h ha.2.1 hh hx,z,hz,ht,hu.symm⟩

theorem no_path (ha : s.Active p) (h : Least p t (value 7) w)
    (hde : CrossPair t p s.d s.e) (hef : CrossPair t p s.e s.f) : False := by
  obtain ⟨b,hd,he⟩ := hde.common h ha.1 ha.2.1 s.de ha.2.2.2.1
  obtain ⟨a,he',hf⟩ := hef.common h ha.2.1 ha.2.2.1 s.ef ha.2.2.2.2
  have hab : a=b := by
    by_contra hh
    have ha' : a=(!b) := by cases a <;> cases b <;> simp_all only [Bool.not_true,Bool.not_false]
    rw [ha'] at he'
    exact not_both h ha.2.2.1 s.ef ha.2.2.2.2 he he'
  subst a
  obtain ⟨z,hz,hez,hdf⟩ := (s.path_restriction ha h (b:=b)
    (fun z hz => ⟨hd z hz,he z hz,hf z hz⟩)).2
  have h1 := hde.singles h hz
  have h2 := hef.singles h hz
  have hne : b ≠ (!b) := by cases b <;> decide
  rw [hez] at h1 h2
  rcases hdf with h0|h0
  · exact hne (h0.symm.trans (h1.resolve_right hne))
  · exact hne (h0.symm.trans (h2.resolve_left hne))

end Arms
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
