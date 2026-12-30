from pathlib import Path
from pair_rows import frontier
w=Path(__file__).parent
ns='OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile'
def rank(xs):return sum(x*3**i for i,x in enumerate(xs))
s=f'''import RouteCheck

/-! Group local entries by the at most four labels visible at the vertex. -/
namespace {ns}

def signCode (d : ℕ) (c : Fin d → ℕ) :=
  (List.finRange d).foldr (fun i a => c i + 3*a) 0

def bucket : ℕ → ℕ → List Entry
'''
for d in [2,3,4]:
 for t,l in sorted(frontier(d).items(),key=lambda a:rank(a[0])):
  s+=f'  | {d}, {rank(t)} => ['+', '.join(f'({h},{g})'for h,g in sorted(l))+']\n'
s+='''  | _, _ => []

def localLabels (d : ℕ) (r : Entry) := fun i : Fin d => colour d r.1 r.2 i.val

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem buckets_verified (d : ℕ) (hd : d=2 ∨ d=3 ∨ d=4) :
    (book d).all (fun r => ((List.finRange d).all fun i => decide (localLabels d r i < 3)) &&
      (bucket d (signCode d (localLabels d r))).contains r)=true := by
  rcases hd with rfl|rfl|rfl <;> decide

theorem in_bucket {d : ℕ} (hd : d=2 ∨ d=3 ∨ d=4) {r : Entry} (hr : r∈book d) :
    (∀ i, localLabels d r i<3) ∧ r∈bucket d (signCode d (localLabels d r)) := by
  have h := List.all_eq_true.mp (buckets_verified d hd) r hr
  simp only [Bool.and_eq_true] at h
  exact ⟨fun i => of_decide_eq_true (List.all_eq_true.mp h.1 i (List.mem_finRange _)),
    List.contains_iff_mem.mp h.2⟩

abbrev Labels := Fin 8 → Fin 3

def choices (L : Layout) (c : Labels) (i : Fin 5) :=
  bucket (L.deg i) (signCode (L.deg i) (fun j => (c (L.pos i j)).val))

theorem assigned {L : Layout} {R : Rows} (h : Coherent L R) :
    ∃ c : Labels, ∀ i, R i∈choices L c i := by
  obtain ⟨hr,f,hf⟩ := h
  let c : Labels := fun e => ⟨f e % 3,Nat.mod_lt _ (by decide)⟩
  refine ⟨c,?_⟩
  intro i
  obtain ⟨h0,h1⟩ := in_bucket (L.degree i) (hr i)
  have he : (fun j => (c (L.pos i j)).val)=localLabels (L.deg i) (R i) := by
    funext j
    change f (L.pos i j) % 3=_
    rw [←hf i j]
    exact Nat.mod_eq_of_lt (h0 j)
  unfold choices
  rwa [he]

def grid (L : Layout) (c : Labels) : List Rows :=
  (choices L c 0).flatMap fun a =>
  (choices L c 1).flatMap fun b =>
  (choices L c 2).flatMap fun d =>
  (choices L c 3).flatMap fun e =>
  (choices L c 4).map fun f => ![a,b,d,e,f]

theorem grid_covers {L : Layout} {R : Rows} (h : Coherent L R) :
    ∃ c, R ∈ grid L c := by
  obtain ⟨c,hc⟩ := assigned h
  refine ⟨c,List.mem_flatMap.mpr ⟨_,hc 0,List.mem_flatMap.mpr ⟨_,hc 1,
    List.mem_flatMap.mpr ⟨_,hc 2,List.mem_flatMap.mpr ⟨_,hc 3,
      List.mem_map.mpr ⟨_,hc 4,?_⟩⟩⟩⟩⟩⟩
  funext i
  fin_cases i <;> rfl

end '''+ns+'\n'
(w/'RouteBucket.lean').write_text(s)
