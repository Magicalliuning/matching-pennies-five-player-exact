import ForkRules

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
variable {t : Tab} {p : Bias}

lemma Wedge.Signal.bill_avg (s k : Signal) (p : Bias) (X Y : Kernel) :
    s.bill k (avg p X) (avg p Y) = avg p (fun z => s.bill k (X z) (Y z)) := by
  simp only [Signal.bill,div_eq_mul_inv,avg_left,avg_add,avg_right]

namespace Triangle
variable (r : Triangle)

lemma reverse_middle (ht : Admissible t) (v : Roll) :
    r.rowJ t false v = Fork.inv (r.rowJ t true v) := by
  funext x y
  let z := patch (internal r.team) v
    (fun j => if j=r.e then !x else if j=r.f then !y else false)
  change decide (output t r.j z = 0) = !(decide (output t r.j z = 1))
  have he : output t r.j z=0 ∨ output t r.j z=1 := ht.2 _ _
  rcases he with hu|hu <;> simp [hu]

lemma path_tree (ht : Admissible t) (p : Bias) (b : Bool) :
    r.pathSquare t p b = avg p (fun v =>
      Fork.tree (sig p ht r.i r.e b) (sig p ht r.k r.f b) (r.rowJ t b v)) := by
  rw [r.row_total ht,r.path_form ht,r.path_form ht]
  unfold Fork.tree
  rw [avg_add,avg_left,avg_left]
  rfl

theorem active_fork (ht : Admissible t) (p : Bias)
    (hs : (sig p ht r.i r.e true).Active)
    (hk : (sig p ht r.k r.f true).Active) :
    64 * lossSq t p r.team ≤ 601/1000 := by
  let s := sig p ht r.i r.e true
  let k := sig p ht r.k r.f true
  have hh := r.col_to_path ht p true
  have hu := r.col_to_path ht p (!true)
  rw [r.path_tree ht] at hh
  rw [r.path_tree ht,sig_rev,sig_rev] at hu
  change colSq t p r.team false ≤ avg p (fun v => Fork.tree s.rev k.rev (r.rowJ t false v)) at hu
  simp only [r.reverse_middle ht] at hu
  let X := fun v => Fork.tree s k (r.rowJ t true v)
  let Y := fun v => Fork.tree s.rev k.rev (Fork.inv (r.rowJ t true v))
  change colSq t p r.team true ≤ avg p X at hh
  change colSq t p r.team false ≤ avg p Y at hu
  have hX : 0 ≤ avg p X := (ms_nn _ _).trans hh
  have hY : 0 ≤ avg p Y := (ms_nn _ _).trans hu
  have hb : s.bill k (avg p X) (avg p Y) ≤ 31/40 := by
    rw [s.bill_avg]
    refine (avg_mono p ?_).trans_eq (avg_const p (31/40))
    intro z
    exact Fork.tree_bound s k hs hk (r.ordered_row ht true r.j r.e r.f z)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hh hu (ms_nn _ _) hX)
    (by norm_num : (0:ℝ)≤64)).trans (s.bill_bound k hs hk hX hY hb)

end Triangle

theorem fork_break {r : Triangle} (ht : Admissible t) (h : Breaks t p r)
    (hk : Lead p t r.k r.j) : False := by
  have h1 := h.1.2
  have h2 := hk.2
  rw [as_cost p ht] at h1
  rw [as_cost p ht,spoke_symm r.jk] at h2
  exact h.2.2.not_ge (r.active_fork ht p h1.le h2.le)

theorem product_1439 (ht : Admissible t) (p : Bias) :
    128 * (headPoly p t * tailPoly p t) ≤ 1439/2000 := by
  by_contra! hh
  obtain ⟨r,hr⟩ := Rising.breaks (show Rising p t from hh) ht
  exact hr.2.1.elim (path_break ht hr) (fork_break ht hr)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
