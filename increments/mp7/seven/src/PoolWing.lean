import PoolPoint
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Extra
noncomputable section

variable {r : Triangle} {p : Bias} {t : Tab} {b : Bool} {g : Kernel}

def triangleTest (r : Triangle) (b : Bool) := requireAll {r.d,r.e,r.f} b

def centerGate (b : Bool) (v u : I) : I :=
  orient b ⟨face b v*(u:ℝ),mul_nonneg (face_range _ _).1 u.property.1,
    mul_le_one₀ (face_range _ _).2 u.property.1 u.property.2⟩

def rally (r : Triangle) (t : Tab) (b : Bool) (f : Gate) : Family :=
  fun x i u => if i=r.k then centerGate b (triangleTest r b i u) (f x)
    else if i∈r.team then triangleTest r b i u else combine r t b f x i u

lemma rally_ok (r : Triangle) (t : Tab) (b : Bool) (f : Gate) :
    Feasible (rally r t b f) := by
  intro d
  obtain ⟨e,he,h⟩ := observer r d
  refine ⟨e,?_⟩
  intro x y hxy i hi
  have hn : i≠r.k := fun h0 => hi (h0 ▸ he)
  funext u
  by_cases hu : i∈r.team
  · simp only [rally,if_neg hn,if_pos hu]
  simp only [rally,if_neg hn,if_neg hu,combine,if_pos (Finset.mem_compl.mpr hu)]
  congr 1
  funext a
  by_cases ha : a.val ∈ internal r.teamᶜ
  · simp only [if_pos ha]
  have hd : a.val≠d := fun heq =>
    hi (h i (Finset.mem_compl.mpr hu) (heq ▸ a.property) (heq ▸ ha))
  simp only [if_neg ha,hxy _ hd]

lemma triangle_row (r : Triangle) (b : Bool) (z : Roll) :
    person (triangleTest r b) b r.i z=lamp r.d b z*lamp r.e b z ∧
    person (triangleTest r b) b r.j z=lamp r.e b z*lamp r.f b z ∧
    person (triangleTest r b) b r.k z=lamp r.d b z*lamp r.f b z := by
  let L : Batch := {r.d,r.e,r.f}
  have hd := r.distinct
  have he (i : Player) (a e : Axis) (hi : r.Two i a e)
      (ha : a∈L) (hb : e∈L) (hne : a≠e) (h1 : i∈a.val) (h2 : i∈e.val) :
      person (triangleTest r b) b i z = lamp a b z*lamp e b z := by
    have hv (d : Axis) (hm : d∈L) : d∈internal r.team := by
      simp only [L,Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl
      · exact r.in_team.1
      · exact r.in_team.2.1
      · exact r.in_team.2.2
    have hu : L.filter (fun d => i∈d.val)={a,e} := by
      ext d
      rw [Finset.mem_filter,show (d ∈ ({a,e}:Batch)) ↔ d=a ∨ d=e by simp]
      constructor
      · exact fun h => hi d (hv d h.1) h.2
      rintro (rfl|rfl)
      · exact ⟨ha,h1⟩
      exact ⟨hb,h2⟩
    change person (requireAll L b) b i z=_
    rw [on_mask,hu]
    simp [stamp,hne]
  refine ⟨he _ _ _ r.as_two.1 (by simp [L]) (by simp [L]) hd.1
    (by rw [r.edges.1];simp) (by rw [r.edges.2.1];simp),
    he _ _ _ r.as_two.2.1 (by simp [L]) (by simp [L]) hd.2.1
      (by rw [r.edges.2.1];simp) (by rw [r.edges.2.2];simp),?_⟩
  rw [mul_comm]
  exact he _ _ _ r.as_two.2.2 (by simp [L]) (by simp [L]) hd.2.2
    (by rw [r.edges.2.2];simp) (by rw [r.edges.1];simp)

lemma rally_form (r : Triangle) (t : Tab) (b : Bool) (f : Gate) (x : Roll) :
    Form r b (rally r t b f x) (fun _ => f x) := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro z
  obtain ⟨hi,hj,hk⟩ := triangle_row r b z
  have hv : person (rally r t b f x) b r.k z =
      person (triangleTest r b) b r.k z*(f x:ℝ) := by
    simp only [rally,person,output,↓reduceIte,centerGate,orient_face]
  rw [hv,hk,mul_assoc]
  refine ⟨?_,?_,rfl⟩
  · simpa [person,output,rally,r.ki.symm,Triangle.team] using hi
  simpa [person,output,rally,r.jk,Triangle.team] using hj

lemma rally_raw (r : Triangle) (t : Tab) (b c : Bool) (f : Gate) (x y : Roll) :
    raw (rally r t b f x) c r.teamᶜ y=raw t c r.teamᶜ (patch (internal r.teamᶜ) x y) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have hn : i≠r.k := fun he => (Finset.mem_compl.mp hi) (by rw [he];simp [Triangle.team])
  simp only [output,rally,combine,if_neg hn,if_neg (Finset.mem_compl.mp hi),if_pos hi,patch]

def retune (r : Triangle) (p : Bias) (b : Bool) (s z : I) : Bias :=
  Function.update (Function.update (Function.update p r.d (orient b s)) r.f (orient b s))
    r.e (orient b z)

lemma retune_inner (r : Triangle) (p : Bias) (b : Bool) (s z : I) :
    prob (retune r p b s z r.d) b=s ∧ prob (retune r p b s z r.e) b=z ∧
      prob (retune r p b s z r.f) b=s := by
  have he (q : I) : prob (orient b q) b=q := by cases b <;> simp [prob,orient,Optimality.flip]
  simp only [retune,Function.update_of_ne r.distinct.1,
    Function.update_of_ne r.distinct.2.2.symm,Function.update_self,
    Function.update_of_ne r.distinct.2.1.symm,he,and_self]

lemma retune_raw (r : Triangle) (p : Bias) (t : Tab) (b c : Bool) (s z : I) :
    avg (retune r p b s z) (raw t c r.teamᶜ)=avg p (raw t c r.teamᶜ) := by
  have hi := Independent.outside t c r
  rw [retune,(hi _ r.in_team.2.1).change,(hi _ r.in_team.2.2).change,(hi _ r.in_team.1).change]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
