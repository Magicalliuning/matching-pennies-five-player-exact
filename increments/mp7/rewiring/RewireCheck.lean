import RewireFive
import BundleEight

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open BinaryReduction (I)
structure Route where
  edge : Fin 8 → Die 5
  gate : Fin 5 → Gate

def legal (r : Route) :=
  (Finset.univ.image r.edge).card≤7 ∧
    ∀ (i : Fin 5), ∀ j∈(r.gate i).inputs, i∈(r.edge j).val

def follows (G : List Gate) (r : Route) (x : Roll (Fin 8)) :=
  ∀ b : Bool, allBits G b x = true → ∀ i, (r.gate i).bit x=b

def checked (G : List Gate) (r : Route) :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool, follows G r (vector x0 x1 x2 x3 x4 x5 x6 x7)

def edge (i j : Fin 5) (h : i≠j) : Die 5 := ⟨{i,j},Finset.card_pair h⟩

lemma follows_all {G : List Gate} {r : Route} (hc : checked G r)
    (x : Roll (Fin 8)) (b : Bool) (h : 0<event G b x) :
    ∀ i, (r.gate i).bit x=b := by
  have hv : vector (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)=x := by
    funext i; fin_cases i <;> rfl
  have hx := hc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  rw [hv] at hx
  apply hx b
  by_contra hn
  simp [event,hn] at h

lemma routing {G : List Gate} {r : Route} (hl : legal r) (hc : checked G r) :
    Resolves r.edge Finset.univ (event G true) (event G false) := by
  intro x y hx hy i _
  by_contra! h
  have hu := uses (r.gate i) x y (fun j hj => h j (hl.2 i j (List.mem_toFinset.mp hj)))
  simp only [Gate.val,follows_all hc x true hx i,follows_all hc y false hy i,
    Bool.false_eq_true,↓reduceIte] at hu
  exact one_ne_zero hu

theorem routed {G : List Gate} {r : Route} (hl : legal r) (hc : checked G r) : Bounded G :=
  fun p _ a _ hw => rewire_five p (routing hl hc)
    (fun _ => (good _ _ _).2) (fun _ => (good _ _ _).2) a hl.1 hw

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
