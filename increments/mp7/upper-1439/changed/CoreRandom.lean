import CoreTable
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Small
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def flagAt (F : Entry) : Rule := fun x y => decide (F x y=1)

lemma flag_order (F : Entry) (h : ∀ x y u v, x ≤ u → y ≤ v → F x y ≤ F u v) :
    ordered (flagAt F) := by
  intro x y u v hx hy
  cases he : flagAt F x y
  · exact Bool.false_le _
  have h0 : F x y=1 := by simpa only [flagAt,decide_eq_true_eq] using he
  have hu := h x y u v hx hy
  rw [h0] at hu
  have hv : F u v=1 := le_antisymm (F u v).property.2 hu
  simp [flagAt,hv]

lemma flag_value (F : Entry) (h : ∀ x y, F x y=0 ∨ F x y=1) (s x y : Bool) :
    face s (F x y) = colour s (flagAt F x y) := by
  rcases h x y with he|he <;> cases s <;> simp [flagAt,he,colour,face,flag]

lemma ord_rows {u : Table 3} (h : Admissible u) :
    ordered (flagAt (row0 u)) ∧ ordered (flagAt (row1 u)) ∧ ordered (flagAt (row2 u)) := by
  have hm {a b c a' b' c' : Bool} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (d : Token) :
      assign a b c d ≤ assign a' b' c' d := by
    unfold assign;split;exact ha;split;exact hb;exact hc
  exact ⟨flag_order _ (fun _ _ _ _ hx hy => h.1 0 (fun d => hm hx hy le_rfl d.val)),
    flag_order _ (fun _ _ _ _ hx hy => h.1 1 (fun d => hm le_rfl hx hy d.val)),
    flag_order _ (fun _ _ _ _ hx hy => h.1 2 (fun d => hm hy le_rfl hx d.val))⟩

lemma det_law {u : Table 3} (h : Admissible u) (p : Token → I) (s : Bool) :
    avg p (evaluate u s) =
      mass3 (p D) (p E) (p J) (flagAt (row0 u)) (flagAt (row1 u)) (flagAt (row2 u)) s := by
  rw [table_law,column,mass3]
  congr 1
  funext x y z
  unfold event event3
  rw [flag_value (row0 u) (fun _ _ => h.2 0 _),flag_value (row1 u) (fun _ _ => h.2 1 _),
    flag_value (row2 u) (fun _ _ => h.2 2 _)]

theorem det_bound {u : Table 3} (h : Admissible u) (p : Token → I) :
    8*(headPoly p u * tailPoly p u) ≤ 6197/10000 := by
  change 8*(avg p (evaluate u true)*avg p (evaluate u false)) ≤ _
  rw [det_law h,det_law h]
  obtain ⟨h0,h1,h2⟩ := ord_rows h
  exact pure (p D).property (p E).property (p J).property h0 h1 h2

theorem random_bound (a b c : I) (F G H : Entry) :
    8*(column a b c F G H true * column a b c F G H false) ≤ 6197/10000 := by
  let p := assign a b c
  let t := make F G H
  obtain ⟨q,u,hu,h1,h2⟩ := Pareto.dominate (by decide : 2 ≤ 3)
    (bprofile p t) (bprofile_meas _ _)
  rw [head_eq] at h1
  rw [tail_eq] at h2
  rw [←made _ _ _ _ _ _ true,←made _ _ _ _ _ _ false]
  have hx (s : Bool) : 0 ≤ avg p (evaluate t s) :=
    avg_nonneg (fun _ => Finset.prod_nonneg fun _ _ => (face_range _ _).1) _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hx false) ((hx true).trans h1))
    (by norm_num : (0:ℝ)≤8)).trans (det_bound hu q)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Small
