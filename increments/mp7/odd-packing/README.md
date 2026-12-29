# Directed pairs and triples in odd cardinality

[OddLinks.packing](OddPack.lean) is the graph part of the [seven-player directed-edge argument](../seven/#a-bound-when-every-player-has-an-outgoing-edge) for arbitrary finite odd vertex sets. Take any relation in which every vertex has an outgoing edge to another vertex. A pair needs an edge in either direction. A triple needs a directed path or two arrows to a common vertex, with three distinct vertices. At least one of the following occurs.

* Four distinct vertices point to the same other vertex.
* Two such triples are disjoint.
* A triple and disjoint pairs cover every vertex.

Use a maximum matching after forgetting orientations. If just one vertex is missed, its outgoing edge extends a matched edge to a triple. Otherwise parity leaves at least three unmatched vertices. An edge between unmatched vertices would enlarge the matching. Two unmatched vertices pointing to different matched edges would give disjoint triples. Pointing to opposite ends of a matched edge would allow an augmentation. Thus all missed vertices point to one vertex. Its mate must point back, point to an unmatched vertex or point to another matched edge. These give four incoming edges, an augmentation or two disjoint triples, respectively.

This uses the standard maximum matching argument. The theorem alone does not extend the seven-player moment estimates to larger teams, nor does it guarantee the outgoing-edge hypothesis. The [signed pair test](../signed-pairs/) is a distinct probability criterion.

Liuning Peng with OpenAI Codex assistance. Run `lake env bash /absolute/path/to/odd-packing/replay.sh` from a built Mathlib v4.33.1 checkout on Linux with Lean 4.33.1. The four [modules](modules) include the shared [Construction import](../seven/src/Construction.lean) at this commit. See [checks](CheckOdd.lean), [results](verification.txt), and [source credits](../README.md).
