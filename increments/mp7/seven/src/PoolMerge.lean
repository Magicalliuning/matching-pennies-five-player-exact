import Redistribute
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Extra
noncomputable section

variable {r : Triangle} {p : Bias} {t : Tab} {b : Bool} {S : Team} {g : Kernel}
abbrev Gate := Roll → I

def combine (r : Triangle) (t : Tab) (b : Bool) (f : Gate) : Family :=
  fun x i u => if i=r.k then orient b (f x) else
    if i ∈ r.teamᶜ then t i (fun d => if d.val ∈ internal r.teamᶜ then u d else x d.val)
    else 0

lemma observer (r : Triangle) (d : Axis) :
    ∃ e : Axis, r.k ∈ e.val ∧
      ∀ i ∈ r.teamᶜ, i ∈ d.val → d ∉ internal r.teamᶜ → i ∈ e.val := by
  by_cases h : ∃ j ∈ r.teamᶜ, j ∈ d.val
  · obtain ⟨j,hj,hd⟩ := h
    have hjk : r.k≠j := fun h => (Finset.mem_compl.mp hj) (by rw [←h];simp [Triangle.team])
    refine ⟨spoke r.k j,by simp [spoke,hjk],?_⟩
    intro i hi hie he
    have hij : i=j := by
      by_contra hn
      have hh := spoke_only hn hie hd
      apply he
      rw [hh]
      simp [internal,spoke,hn,Finset.insert_subset_iff,hi,hj]
    simp [hij,spoke,hjk]
  exact ⟨r.d,by rw [r.edges.1];simp,fun i hi hd _ => (h ⟨i,hi,hd⟩).elim⟩

lemma combine_ok (r : Triangle) (t : Tab) (b : Bool) (f : Gate) :
    Feasible (combine r t b f) := by
  intro d
  obtain ⟨e,he,h⟩ := observer r d
  refine ⟨e,?_⟩
  intro x y hxy i hi
  have hn : i≠r.k := fun h0 => hi (h0 ▸ he)
  funext u
  unfold combine
  rw [if_neg hn,if_neg hn]
  by_cases hu : i ∈ r.teamᶜ
  · rw [if_pos hu,if_pos hu]
    congr 1
    funext a
    by_cases ha : a.val ∈ internal r.teamᶜ
    · simp only [if_pos ha]
    have hd : a.val≠d := fun heq => hi (h i hu (heq ▸ a.property) (heq ▸ ha))
    simp only [if_neg ha,hxy _ hd]
  simp [hu]

lemma decompose (r : Triangle) : r.e.valᶜ=insert r.k r.teamᶜ := by
  ext i
  simp only [r.edges.2.1,Triangle.team,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
  by_cases h : i=r.k
  · subst i;simp [r.ki,r.jk.symm]
  tauto

lemma combine_row (r : Triangle) (t : Tab) (b c : Bool) (f : Gate) (x y : Roll) :
    raw (combine r t b f x) c r.e.valᶜ y =
      face c (orient b (f x))*raw t c r.teamᶜ (patch (internal r.teamᶜ) x y) := by
  rw [decompose,raw,Finset.prod_insert (by simp [Triangle.team])]
  have he : output (combine r t b f x) r.k y = orient b (f x) :=
    by simp [output,combine]
  rw [he]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hn : i≠r.k := fun h => (Finset.mem_compl.mp hi) (by rw [h];simp [Triangle.team])
  simp only [output,combine,if_neg hn,if_pos hi,patch]

def earn (p : Bias) (u v : Kernel) := avg p (fun z => u z*v z)
def good (p : Bias) (F : Kernel) (f : Gate) := avg p (fun z => (f z:ℝ)*F z)
def bad (p : Bias) (F : Kernel) (f : Gate) := avg p (fun z => (1-(f z:ℝ))*F z)

lemma merged (r : Triangle) (t : Tab) (b c : Bool) (f : Gate) (p : Bias) :
    residual (combine r t b f) r.e p p c =
      avg p (fun x => face c (orient b (f x))*block t p c r.teamᶜ x) := by
  unfold Extra.residual block
  apply congrArg (avg p)
  funext x
  rw [funext (combine_row r t b c f x),avg_left]

theorem harmonic (r : Triangle) (t : Tab) (b : Bool) (f : Gate) (p : Bias) :
    let A := good p (block t p b r.teamᶜ) f
    let B := bad p (block t p (!b) r.teamᶜ) f
    A*B ≤ value 7*(A+B) := by
  have h := guard (combine_ok r t b f) r.e p p b
  rw [merged,merged] at h
  simp only [orient_face,orient_other] at h
  exact h

lemma unpatch (hg : Uses (internal S)ᶜ g) (t : Tab) (p : Bias) (b : Bool) :
    earn p g (block t p b S) = Soft.pay t p b S g := by
  unfold earn Soft.pay block
  rw [←patch_avg (internal S) p (fun z => g z*raw t b S z)]
  have he (x y : Roll) : g (patch (internal S) x y) = g x :=
    hg _ _ (fun d hd => by simp [patch,Finset.mem_compl.mp hd])
  simp only [he,avg_left]

theorem local_harmonic (r : Triangle) (t : Tab) (b : Bool) (p : Bias)
    (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) (hu : Uses (internal r.teamᶜ)ᶜ g) :
    let A := Soft.pay t p b r.teamᶜ g
    let B := avg p (raw t (!b) r.teamᶜ) - Soft.pay t p (!b) r.teamᶜ g
    A*B ≤ value 7*(A+B) := by
  let f : Gate := fun z => ⟨g z,hg z⟩
  have h := harmonic r t b f p
  have h1 : good p (block t p b r.teamᶜ) f=Soft.pay t p b r.teamᶜ g :=
    unpatch hu t p b
  have h2 : bad p (block t p (!b) r.teamᶜ) f =
      avg p (raw t (!b) r.teamᶜ)-Soft.pay t p (!b) r.teamᶜ g := by
    have hf : Uses (internal r.teamᶜ)ᶜ (fun x => 1-g x) := by
      intro x y hx;dsimp only;rw [hu _ _ hx]
    change earn p (fun x => 1-g x) (block t p (!b) r.teamᶜ) = _
    rw [unpatch hf]
    unfold Soft.pay
    simp only [sub_mul,one_mul,avg_sub]
  dsimp only at h
  rwa [h1,h2] at h

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
