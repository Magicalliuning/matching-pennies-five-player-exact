import OrbitAction

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx Present Can Tuple Store)
open Bundles.Profile (Rows Entry)
variable {L : Layout} {E : List Tuple} {k : ℕ}

def total (L : Layout) (k : ℕ) :=
  let n := fun i => (localOptions L (decode k) i).length
  n 0*n 1*n 2*n 3*n 4

def readRow (l : List Entry) (n : ℕ) := (l[n]?).getD (0,0)

def sampleAt (L : Layout) (k n : ℕ) : Rows :=
  let A := localOptions L (decode k)
  let n3 := n / (A 4).length
  let n2 := n3 / (A 3).length
  let n1 := n2 / (A 2).length
  let n0 := n1 / (A 1).length
  ![readRow (A 0) n0,readRow (A 1) (n1%(A 1).length),
    readRow (A 2) (n2%(A 2).length),readRow (A 3) (n3%(A 3).length),
    readRow (A 4) (n%(A 4).length)]

lemma row_exists {r : Entry} {l : List Entry} (h : r∈l) :
    ∃ n<l.length, readRow l n=r := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  exact ⟨i,hi,by simp [readRow,hi,he]⟩

lemma digit_join {n x m y : ℕ} (hx : x<n) (hy : y<m) :
    ∃ u<n*m,u/m=x ∧ u%m=y := by
  refine ⟨y+m*x,?_,?_,?_⟩
  · calc
      _ < m + m*x := Nat.add_lt_add_right hy _
      _ = (x+1)*m := by ring
      _ ≤ n*m := Nat.mul_le_mul_right _ hx
  · rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hy),Nat.div_eq_of_lt hy,zero_add]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]

lemma numbered {R : Rows} (h : Config L (decode k) R) :
    ∃ n<total L k,sampleAt L k n=R := by
  obtain ⟨a,ha,ea⟩ := row_exists (h 0)
  obtain ⟨b,hb,eb⟩ := row_exists (h 1)
  obtain ⟨c,hc,ec⟩ := row_exists (h 2)
  obtain ⟨d,hd,ed⟩ := row_exists (h 3)
  obtain ⟨e,he,ee⟩ := row_exists (h 4)
  obtain ⟨x,hx,h1,h2⟩ := digit_join ha hb
  obtain ⟨y,hy,h3,h4⟩ := digit_join hx hc
  obtain ⟨z,hz,h5,h6⟩ := digit_join hy hd
  obtain ⟨u,hu,h7,h8⟩ := digit_join hz he
  refine ⟨u,hu,?_⟩
  simp only [sampleAt,h7,h8,h5,h6,h3,h4,h1,h2,ea,eb,ec,ed,ee]
  funext i; fin_cases i <;> rfl

def verifyPart (G : ℕ → Chart) (Z : Store L E) (k a b data : ℕ) :=
  (List.range (b-a)).all fun j =>
    route G Z (sampleAt L k (a+j)) ((data >>> (24*j)) % 16777216)

def Done (L : Layout) (h : Present L) (E : List Tuple) (k a b : ℕ) :=
  ∀ j, a≤j → j<b → Stored L (sampleAt L k j) → Reached L h E (sampleAt L k j)

theorem done_range {G : ℕ → Chart} {Z : Store L E} {a b data : ℕ}
    (hp : Present L) (hl : localSpec L) (ha : Charts L G)
    (h : verifyPart G Z k a b data=true) : Done L hp E k a b := by
  intro j hj hj' hR
  have h0 := List.all_eq_true.mp h (j-a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hj] at h0
  exact hit_sound hp hl ha hR h0

theorem done_append {hp : Present L} {a b c : ℕ}
    (h : Done L hp E k a b) (g : Done L hp E k b c) : Done L hp E k a c := by
  intro j hj hj'
  rcases lt_or_ge j b with h₁|h₁
  · exact h j hj h₁
  exact g j h₁ hj'

def Ready (L : Layout) (hp : Present L) (E : List Tuple) (k : ℕ) :=
  ∀ R,Stored L R → Config L (decode k) R → Reached L hp E R

theorem ready {hp : Present L} (h : Done L hp E k 0 (total L k)) :
    Ready L hp E k := by
  intro R hr hc
  obtain ⟨j,hj,rfl⟩ := numbered hc
  exact h j (Nat.zero_le _) hj hr

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
