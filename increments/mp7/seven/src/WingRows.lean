import AllBits

/-! Exact conditional two-colour probabilities for two degree-two
vertices with a common third neighbour. All three internal axes
remain free to change bias. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p u : Bias} {a : Axis} {r : Triangle} {b : Bool}

def rim (p : Bias) (r : Triangle) : Batch := ((ports p r.k).erase r.d).erase r.f

namespace Wing
lemma left_ports (h : Wing p r a) : ports p r.i={r.d,r.e} := by
  ext x
  rw [ports,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hx,hi⟩
    have he := h.ti.sides hx hi
    rw [spoke_symm r.ki] at he
    exact he.symm
  · rintro (rfl|rfl)
    · exact ⟨h.ld,by rw [r.edges.1];simp⟩
    · exact ⟨h.le,by rw [r.edges.2.1];simp⟩

lemma right_ports (h : Wing p r a) : ports p r.j={r.e,r.f} := by
  ext x
  rw [ports,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hx,hj⟩
    have he := h.tj.sides hx hj
    rw [spoke_symm r.ij] at he
    exact he
  · rintro (rfl|rfl)
    · exact ⟨h.le,by rw [r.edges.2.1];simp⟩
    · exact ⟨h.lf,by rw [r.edges.2.2];simp⟩

lemma in_rim (h : Wing p r a) : a ∈ rim p r :=
  Finset.mem_erase.mpr ⟨h.indep.2.2,Finset.mem_erase.mpr
    ⟨h.indep.1,Finset.mem_filter.mpr ⟨h.la,h.center⟩⟩⟩

lemma center_ports (h : Wing p r a) (b : Bool) (z : Roll) :
    stamp b (ports p r.k) z=lamp r.d b z * (lamp r.f b z * stamp b (rim p r) z) := by
  have hd : r.d ∈ ports p r.k := Finset.mem_filter.mpr ⟨h.ld,by rw [r.edges.1];simp⟩
  have hf : r.f ∈ (ports p r.k).erase r.d :=
    Finset.mem_erase.mpr ⟨r.distinct.2.2,Finset.mem_filter.mpr ⟨h.lf,by rw [r.edges.2.2];simp⟩⟩
  unfold stamp rim
  rw [←Finset.mul_prod_erase _ _ hd,←Finset.mul_prod_erase _ _ hf]

end Wing

lemma rim_far (p : Bias) (r : Triangle) : Disjoint (rim p r) (internal r.team) := by
  apply Finset.disjoint_left.mpr
  intro d hd hi
  obtain ⟨hf,hd⟩ := Finset.mem_erase.mp hd
  obtain ⟨he,hd⟩ := Finset.mem_erase.mp hd
  exact (r.as_two.2.2 d hi (Finset.mem_filter.mp hd).2).elim hf he

lemma rim_patch (p : Bias) (r : Triangle) (b : Bool) (z y : Roll) :
    stamp b (rim p r) (patch (internal r.team) z y) = stamp b (rim p r) z := by
  apply stamp_read
  intro d hd
  simp [patch,Finset.disjoint_left.mp (rim_far p r) hd]

lemma lamp_patch (b : Bool) (z y : Roll) {G : Team} {d : Axis} (hd : d ∈ internal G) :
    lamp d b (patch (internal G) z y) = flag (dye b (y d)) := by
  cases b <;> cases hh : y d <;> simp [lamp,patch,flag,dye,hd,hh]

namespace Wing
lemma components (h : Wing p r a) (b : Bool) (z y : Roll) :
    let x := patch (internal r.team) z y
    let D := flag (dye b (y r.d))
    let E := flag (dye b (y r.e))
    let F := flag (dye b (y r.f))
    person (coded p b) b r.i x = D*E ∧
    person (coded p b) b r.j x = E*F ∧
    person (coded p b) b r.k x = D*(F*stamp b (rim p r) z) := by
  dsimp only
  rw [coded_read,coded_read,coded_read,h.left_ports,h.right_ports,h.center_ports,rim_patch]
  have h0 (d e : Axis) (hde : d≠e) (u : Roll) :
      stamp b {d,e} u=lamp d b u*lamp e b u := by simp [stamp,hde]
  rw [h0 _ _ r.distinct.1,h0 _ _ r.distinct.2.1,
    lamp_patch _ _ _ r.in_team.1,lamp_patch _ _ _ r.in_team.2.1,lamp_patch _ _ _ r.in_team.2.2]
  exact ⟨rfl,rfl,rfl⟩

def dark (x y z : ℝ) := 1-y*(x+z-x*z)
def wingGate (s : Bool) (x y z : Bool) (c : ℝ) :=
  if s then flag x*flag y * (flag y*flag z) * (flag x*(flag z*c)) else
    (1-flag x*flag y)*(1-flag y*flag z)*(1-flag x*(flag z*c))

lemma cond (h : Wing p r a) (b s : Bool) (u : Bias) (z : Roll) :
    block (coded p b) u (dye b s) r.team z =
    law3 (prob (u r.d) b) (prob (u r.e) b) (prob (u r.f) b)
      (fun x y v => wingGate s x y v (stamp b (rim p r) z)) := by
  rw [←law3_apply u r.distinct.1 r.distinct.2.1 r.distinct.2.2 b]
  apply congrArg (avg u)
  funext y
  have he (c : Bool) (x : Roll) : raw (coded p b) c r.team x =
      person (coded p b) c r.i x*person (coded p b) c r.j x*person (coded p b) c r.k x := by
    unfold raw person
    rw [Triangle.team,Finset.prod_insert (by simp [r.ij,r.ki.symm]),
      Finset.prod_insert (by simp [r.jk]),Finset.prod_singleton,mul_assoc]
  rw [he]
  obtain ⟨h0,h1,h2⟩ := h.components b z y
  cases s
  · rw [show dye b false=(!b) by cases b <;> rfl,person_flip,person_flip,person_flip,h0,h1,h2];rfl
  · rw [show dye b true=b by cases b <;> rfl,h0,h1,h2];rfl

lemma bright (h : Wing p r a) (b : Bool) (u : Bias) (z : Roll) :
    block (coded p b) u b r.team z =
    prob (u r.d) b * prob (u r.e) b * prob (u r.f) b * stamp b (rim p r) z := by
  have he := h.cond b true u z
  rw [show dye b true=b by cases b <;> rfl] at he
  rw [he]
  simp [law3,bern,wingGate,flag]
  ring

lemma shade (h : Wing p r a) (b : Bool) (u : Bias) (z : Roll) :
    block (coded p b) u (!b) r.team z =
      dark (prob (u r.d) b) (prob (u r.e) b) (prob (u r.f) b) -
        prob (u r.d) b * prob (u r.f) b * (1-prob (u r.e) b)*stamp b (rim p r) z := by
  have he := h.cond b false u z
  rw [show dye b false=(!b) by cases b <;> rfl] at he
  rw [he]
  simp [law3,bern,wingGate,flag,dark]
  ring

end Wing
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
