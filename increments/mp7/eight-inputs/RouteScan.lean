import RouteBucket

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
open Cell (Safe)

def digit (n : ℕ) : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
def labels (n : ℕ) : Labels :=
  ![digit (n/2187),digit (n/729),digit (n/243),digit (n/81),digit (n/27),
    digit (n/9),digit (n/3),digit n]

theorem labels_all (c : Labels) : ∃ n < 6561, labels n=c := by
  let n := (c 0).val*2187 + (c 1).val*729 + (c 2).val*243 + (c 3).val*81 +
    (c 4).val*27 + (c 5).val*9 + (c 6).val*3 + (c 7).val
  refine ⟨n,by unfold n;omega,?_⟩
  funext j
  apply Fin.ext
  fin_cases j <;> simp [labels,digit,n] <;> omega

abbrev Action := ℕ → Perm
abbrev Tape := ℕ → ℕ

def scan (L : Layout) (act : Action) : List Rows → ℕ → Bool
  | [], _ => true
  | R :: rs, t => trial L act R (t%65536) && scan L act rs (t/65536)

theorem scan_sound {L : Layout} {act : Action} {R : Rows} {rs : List Rows} {t : ℕ}
    (h : scan L act rs t=true) (hr : R∈rs) :
    Safe (flag (GoodH L R)) (flag (GoodT L R)) := by
  induction rs generalizing t with
  | nil => simp at hr
  | cons r rs ih =>
    simp only [scan,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl|hr
    · exact trial_sound h.1
    exact ih h.2 hr

def pass (L : Layout) (act : Action) (t : Tape) (n : ℕ) :=
  scan L act (grid L (labels n)) (t n)

def interval (L : Layout) (act : Action) (t : Tape) (a b : ℕ) :=
  (List.range (b-a)).all fun j => pass L act t (a+j)

def Checked (L : Layout) (a b : ℕ) :=
  ∀ n, a≤n → n<b → ∀ R∈grid L (labels n),
    Safe (flag (GoodH L R)) (flag (GoodT L R))

theorem segment {L : Layout} {act : Action} {t : Tape} {a b : ℕ}
    (h : interval L act t a b = true) : Checked L a b := by
  intro n hn he R hr
  have h0 := List.all_eq_true.mp h (n-a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hn] at h0
  exact scan_sound h0 hr

theorem append {L : Layout} {a b c : ℕ} (h : Checked L a b)
    (g : Checked L b c) : Checked L a c := by
  intro n hn he
  rcases lt_or_ge n b with h1|h1
  · exact h n hn h1
  exact g n h1 he

theorem all_checked {L : Layout}
    (h : Checked L 0 6561) : Universal L := by
  apply (criterion L).mpr
  intro R hr
  obtain ⟨c,hc⟩ := grid_covers hr
  obtain ⟨n,hn,rfl⟩ := labels_all c
  exact h n (Nat.zero_le _) hn R hc

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
