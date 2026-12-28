import LeafMask

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t u : Tab} {a : Axis} {b : Bool} {g : Kernel} {r : Triangle} {w : ℝ}

lemma Wing.tight (h : Wing p r a) (ht : Least p t (value 7) w) :
    ∃ c, r.TightTwo t p c := by
  have h1 : CrossPair t p r.d r.e := by
    apply cross_of_local ht.admissible (i:=r.i)
    intro d hd hi
    have hh := h.ti.sides hd hi
    rw [spoke_symm r.ki] at hh
    exact hh.symm
  have h2 : CrossPair t p r.e r.f := by
    apply cross_of_local ht.admissible (i:=r.j)
    intro d hd hi
    have hh := h.tj.sides hd hi
    rw [spoke_symm r.ij] at hh
    exact hh
  have hd : ¬Disjoint r.d.val r.e.val := by
    intro h0
    exact Finset.disjoint_left.mp h0 (show r.i ∈ r.d.val by rw [r.edges.1];simp)
      (by rw [r.edges.2.1];simp)
  have hf : ¬Disjoint r.e.val r.f.val := by
    intro h0
    exact Finset.disjoint_left.mp h0 (show r.j ∈ r.e.val by rw [r.edges.2.1];simp)
      (by rw [r.edges.2.2];simp)
  obtain ⟨c,hd',he⟩ := h1.common ht h.ld h.le r.distinct.1 hd
  obtain ⟨s,he',hf'⟩ := h2.common ht h.le h.lf r.distinct.2.1 hf
  have hsc : s=c := by
    by_contra hn
    have hu : s=(!c) := by cases s <;> cases c <;> simp at hn ⊢
    rw [hu] at he'
    exact not_both ht h.lf r.distinct.2.1 hf he he'
  subst s
  exact ⟨c,(fun z hz => ⟨hd' _ hz,he _ hz,hf' _ hz⟩),
    fun z hz => ⟨h1.singles ht hz,h2.singles ht hz⟩⟩

lemma Wing.kept (h : Wing p r a) (ht : Admissible t) (hs : r.TightTwo t p b)
    {L : Batch} (hl : L ⊆ extAt r.team r.k) (hu : ∀ d ∈ L, Forces t p d b) :
    ∀ c z, Wins t p c z → win (arrange r t p b L) c z=1 := by
  intro c z hz
  let u := arrange r t p b L
  obtain ⟨hi,hj,hk⟩ := (h.form ht b hl).rows z
  apply Finset.prod_eq_one
  intro i _
  change person u c i z=1
  by_cases ha : i ∈ r.team
  · simp only [Triangle.team,Finset.mem_insert,Finset.mem_singleton] at ha
    by_cases hc : c=b
    · subst c
      obtain ⟨hd,he,hf⟩ := hs.1 z hz
      have hg : gForm r t b L z=1 := by
        rw [gForm,r.middle_equal _ hd hf,hz.person_one ht,stamp_one (fun d hu' => hu d hu' z hz),
          one_mul]
      unfold u
      rcases ha with rfl|rfl|rfl <;> simp [hi,hj,hk,lamp,hd,he,hf,hg]
    · have hc' : c=(!b) := by cases c <;> cases b <;> simp at hc ⊢
      subst c
      obtain ⟨hu',hv'⟩ := hs.2 z hz
      rw [person_flip]
      unfold u
      have h0 (d : Axis) (hd : z d=(!b)) : lamp d b z=0 := by cases b <;> simp [lamp,hd]
      rcases ha with rfl|rfl|rfl
      · rw [hi]
        rcases hu' with hu'|hu' <;> rw [h0 _ hu'] <;> ring
      · rw [hj]
        rcases hv' with hv'|hv' <;> rw [h0 _ hv'] <;> ring
      · rw [hk]
        by_cases hd : z r.d=b
        · by_cases hf : z r.f=b
          · have he := hz.person_one ht r.k
            rw [person_flip] at he
            rw [gForm,r.middle_equal _ hd hf,show person t b r.k z=0 by linarith]
            ring
          · simp [lamp,hf]
        · simp [lamp,hd]
  · have hne : i≠r.i ∧ i≠r.j ∧ i≠r.k := by simpa [Triangle.team] using ha
    have he : person u c i z=person t c i z := by
      simp [u,person,output,arrange,hne.1,hne.2.1,hne.2.2]
    rw [he]
    exact hz.person_one ht i

lemma Form.blocks (h : Form r b t g) (u : Bias) (c : Bool) (z : Roll) :
    block t u (dye b c) r.team z =
    if c then prob (u r.d) b*prob (u r.f) b*prob (u r.e) b*g z else
      Soft.rebate (1-prob (u r.e) b*(prob (u r.d) b+prob (u r.f) b-prob (u r.d) b*prob (u r.f) b))
        (prob (u r.d) b*prob (u r.f) b*(1-prob (u r.e) b)) g z := by
  unfold block
  simp only [h.shadow]
  exact r.shadow_law h.arms u b c z

lemma Form.g_independent (h : Form r b t g) : Independent r g := by
  intro e he x y hxy
  apply h.arms
  intro d hd
  exact hxy d (fun hh => (Finset.mem_filter.mp hd).2.2 (hh.symm ▸ he))

lemma Form.bright (h : Form r b t g) (u : Bias) (z : Roll) :
    block t u b r.team z=prob (u r.d) b*prob (u r.e) b*prob (u r.f) b*g z := by
  have hu := h.blocks u true z
  rw [show dye b true=b by cases b <;> rfl] at hu
  rw [hu,if_pos rfl];ring

lemma Form.shade (h : Form r b t g) (u : Bias) (z : Roll) :
    block t u (!b) r.team z =
      Wing.dark (prob (u r.d) b) (prob (u r.e) b) (prob (u r.f) b) -
        prob (u r.d) b * prob (u r.f) b * (1-prob (u r.e) b)*g z := by
  have hu := h.blocks u false z
  rw [show dye b false=(!b) by cases b <;> rfl] at hu
  exact hu

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
