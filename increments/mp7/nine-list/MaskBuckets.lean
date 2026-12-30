import MaskShare

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
variable {L : Layout}

def Good (L : Layout) (rs : List Tuple) := ∀ r∈rs,Can L r.rows

def trials (L : Layout) (groups : List (Bundle × List Tuple)) :=
  groups.all fun z => check L z.1 && z.2.all (fits L z.1)

theorem many {G : List (Bundle × List Tuple)} (s : Present L) (h : trials L G=true) :
    Good L (G.flatMap Prod.snd) := by
  intro r hr
  obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hr
  have hh := List.all_eq_true.mp h z hz
  rw [Bool.and_eq_true] at hh
  exact shared s hh.1 (List.all_eq_true.mp hh.2 r hm)

theorem direct {rs : List Tuple} (h : SafeList L rs) : Good L rs :=
  fun _ hr => can_of_escape (h _ hr)

theorem link {a b : List Tuple} (ha : Good L a) (hb : Good L b) : Good L (a++b) :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem not_here {a : List Tuple} (ha : Good L a) {R : Profile.Rows}
    (hn : ¬Can L R) : tuple R∉a := by
  intro h
  have hh := ha _ h
  rw [row_eq] at hh
  exact hn hh

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
