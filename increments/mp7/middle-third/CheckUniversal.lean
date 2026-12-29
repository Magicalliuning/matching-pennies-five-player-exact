import AllSizes
open OMA.S_matching_pennies_pairwise_shared_dice SharedDice.Universal
open SharedDice.Certificate.Majority
#print axioms SharedDice.Certificate.Majority.cert
#print axioms SharedDice.Certificate.Majority.certificate
#print axioms SharedDice.Universal.both
#print axioms SharedDice.Universal.eight
#print axioms SharedDice.Universal.triple_cost
#print axioms SharedDice.Universal.product
#print axioms SharedDice.Universal.must_vote
#print axioms SharedDice.Universal.free_star
#check SharedDice.Universal.product
#check SharedDice.Universal.free_star
example {n : ℕ} {p : Die n → ℝ} {f : Fin n → (Die n → Fin 2) → ℝ}
    (hp : p∈Set.Icc 0 1) (hf : valid f) (i : Fin n) (j k l : Other i)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hj : p (edge i j)∈Set.Icc (1/3:ℝ) (2/3))
    (hk : p (edge i k)∈Set.Icc (1/3:ℝ) (2/3))
    (hl : p (edge i l)∈Set.Icc (1/3:ℝ) (2/3))
    (h : ∀ x, f i x=vote (x (edge i j)) (x (edge i k)) (x (edge i l))) :
    2^n*heads p f*tails p f ≤ 615/1000 :=
  SharedDice.Universal.product hp hf i j k l hjk hjl hkl hj hk hl h
