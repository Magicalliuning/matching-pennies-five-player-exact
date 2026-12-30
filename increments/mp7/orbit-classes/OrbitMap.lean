import OrbitReturn

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx X Present Can Tuple state read assemble assembly atEntry)
open Bundles.Profile (Entry)
set_option maxRecDepth 12000
set_option exponentiation.threshold 1200

/-- The numerical lookup is a search hint. Its action is validated on every
entry of the corresponding finite book at each vertex. -/
def recode (size salt data : ℕ) (r : Entry) : Entry :=
  let idx := ((r.1 ^^^ (r.2*salt)) ^^^ (r.2 >>> 7) ^^^ (r.1 >>> 4)) % size
  atEntry (data >>> (32*idx))

def chartsFrom (c : Chart) (L : List Chart) (j : ℕ) := L[j]?.getD c

lemma charts_ok {c : Chart} {q : List Chart} {L : Layout}
    (h : q.all (goodChart L)=true) (hc : goodChart L c=true) : Charts L (chartsFrom c q) :=
  fun j => getD_all h hc j

theorem charts_piece {a b : List Chart} {L : Layout} (h : a.all (goodChart L)=true)
    (k : b.all (goodChart L)=true) : (a++b).all (goodChart L)=true := by
  simp only [List.all_append,h,k,Bool.and_self]

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
