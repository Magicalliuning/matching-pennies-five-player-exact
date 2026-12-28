import Switching
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b c : Bool} {w : ℝ} {i : Player} {X Y : Kernel}

def valueAt (r : Triangle) (t : Tab) (b : Bool) (i : Player) : Kernel :=
  fun z => Solo.leaf r t b (z r.e) i z
def L (r : Triangle) (t : Tab) (b c : Bool) := Solo.leaf r t b c r.i
def R (r : Triangle) (t : Tab) (b c : Bool) := Solo.leaf r t b c r.j
def a (r : Triangle) (t : Tab) (p : Bias) (b c : Bool) :=
  Solo.head t p b r.teamᶜ (L r t b c) (R r t b c)
def u (r : Triangle) (t : Tab) (p : Bias) (b c : Bool) :=
  crossPay t p b r.teamᶜ (L r t b c)
def v (r : Triangle) (t : Tab) (p : Bias) (b c : Bool) :=
  crossPay t p b r.teamᶜ (R r t b c)

lemma raw_child (r : Triangle) (t : Tab) (b c e : Bool) :
    raw (child r t b c) e r.teamᶜ = raw t e r.teamᶜ := by
  funext z
  refine Finset.prod_congr rfl fun i hi => ?_
  change person (clamped (decorate r t b) r.e c) e i z=person t e i z
  rw [clamp_person]
  have hn := Finset.mem_compl.mp hi
  have he : i≠r.k := fun h => hn (by rw [h];simp [Triangle.team])
  have hi' : i∉r.e.val := fun hh => hn ((Finset.mem_filter.mp r.in_team.2.1).2 hh)
  simp only [person,output,decorate,if_neg he,if_neg hn]
  congr 2
  funext a
  exact Function.update_of_ne (show a.val≠r.e from fun h => hi' (h ▸ a.property)) _ _

lemma child_pos (r : Triangle) (ht : Admissible t) (p : Bias) (b c : Bool) :
    winMass (decorate r t b) b (pin p r.e c)=prob (p r.d) b*prob (p r.f) b*a r t p b c := by
  rw [←Extra.clamp_win]
  change winMass (child r t b c) b p=_
  rw [(mode r ht b c).plus,Soft.pay,raw_child]
  rfl

lemma child_neg (r : Triangle) (ht : Admissible t) (p : Bias) (b c : Bool) :
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    winMass (decorate r t b) (!b) (pin p r.e c) =
      (1-x*y)*back t p b r.teamᶜ - x*(1-y)*u r t p b c-y*(1-x)*v r t p b c := by
  dsimp only
  rw [←Extra.clamp_win]
  change winMass (child r t b c) (!b) p=_
  rw [(mode r ht b c).minus,Soft.pay,Soft.pay,raw_child]
  rfl

lemma omit_left (r : Triangle) (ht : Admissible t) (p : Bias) (b c : Bool) :
    avg (pin p r.e c) (raw (decorate r t b) (!b) r.d.valᶜ)=
      back t p b r.teamᶜ-prob (p r.f) b*v r t p b c := by
  have he (z : Roll) :
      raw (decorate r t b) (!b) r.d.valᶜ (Function.update z r.e c)=raw (child r t b c) (!b) r.d.valᶜ z := by
    exact Finset.prod_congr rfl fun _ _ => (clamp_person _ _ _ _ _ _).symm
  rw [←Extra.update_pin,funext he,(mode r ht b c).omit_i,Soft.pay,raw_child]
  rfl

lemma omit_right (r : Triangle) (ht : Admissible t) (p : Bias) (b c : Bool) :
    avg (pin p r.e c) (raw (decorate r t b) (!b) r.f.valᶜ)=
      back t p b r.teamᶜ-prob (p r.d) b*u r t p b c := by
  have he (z : Roll) :
      raw (decorate r t b) (!b) r.f.valᶜ (Function.update z r.e c)=raw (child r t b c) (!b) r.f.valᶜ z := by
    exact Finset.prod_congr rfl fun _ _ => (clamp_person _ _ _ _ _ _).symm
  rw [←Extra.update_pin,funext he,(mode r ht b c).omit_j,Soft.pay,raw_child]
  rfl

lemma omit_pair (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    avg p (raw (decorate r t b) (!b) r.e.valᶜ) =
    (1-prob (p r.d) b*prob (p r.f) b)*back t p b r.teamᶜ := by
  have he : raw (decorate r t b) (!b) r.e.valᶜ=raw (child r t b b) (!b) r.e.valᶜ := by
    funext z
    refine Finset.prod_congr rfl fun i hi => ?_
    have hh := clamped_outside (d:=r.e) (u:=decorate r t b) (t:=decorate r t b)
      (fun _ _ => rfl) b i (Finset.mem_compl.mp hi)
    simp only [child,output,hh.symm]
  rw [he,(mode r ht b b).omit_both,raw_child]
  rfl

lemma select_mean {f : Kernel} (hg : Independent r X) (c : Bool)
    (h : ∀ z, z r.e=c → f z=X z) (p : Bias) :
    avg (pin p r.e c) f=avg p X := by
  rw [←pin_relabel p r.e c X (hg _ r.in_team.2.1)]
  unfold avg
  apply Finset.sum_congr rfl
  intro z _
  rcases (mass_good (pin p r.e c) z).eq_or_lt with h0|h0
  · rw [←h0,zero_mul,zero_mul]
  rw [h z (support_pin_eq h0)]

lemma value_outer (r : Triangle) (t : Tab) (b : Bool) (i : Player) (hi : i∈r.team) :
    Uses (internal r.teamᶜ)ᶜ (valueAt r t b i) := by
  intro z y h
  have he : r.e ∈ (internal r.teamᶜ)ᶜ := Finset.mem_compl.mpr (by
    intro hh
    have hi : r.i ∈ r.e.val := by rw [r.edges.2.1];simp
    exact (Finset.mem_compl.mp ((Finset.mem_filter.mp hh).2 hi)) (by simp [Triangle.team]))
  rw [valueAt,valueAt,h _ he]
  unfold Solo.leaf person
  exact congrArg (face b) (output_ext (G:=r.team) (i:=i) (t:=t) (z:=z) (u:=y)
    (fun d hd => h d (Finset.mem_compl.mpr (fun hu => (Finset.mem_compl.mp
      ((Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hd).2.1)) hi))) _)

def combine (r : Triangle) (t : Tab) (b : Bool) :=
  pair (valueAt r t b r.i) (valueAt r t b r.j)

lemma selected (r : Triangle) (ht : Admissible t) (p : Bias) (b c e : Bool) :
    Soft.pay t (pin p r.e c) e r.teamᶜ (combine r t b) =
      Solo.head t p e r.teamᶜ (L r t b c) (R r t b c) := by
  have hh := mode r ht b c
  apply select_mean (r:=r) (((outer_ignore hh.left).mul (outer_ignore hh.right)).mul
    (Independent.outside t e r)) c
  intro z hz
  simp only [combine,pair,valueAt,hz]

lemma select_merge (r : Triangle) (t : Tab) (b : Bool) (p : Bias) :
    let A := Soft.pay t p b r.teamᶜ (combine r t b)
    let B := back t p b r.teamᶜ
    let J := crossPay t p b r.teamᶜ (combine r t b)
    A*(B-J) ≤ value 7*(A+(B-J)) := by
  apply Pool.local_harmonic
  · intro z
    unfold combine pair valueAt Solo.leaf
    exact ⟨mul_nonneg (face_range _ _).1 (face_range _ _).1,
      mul_le_one₀ (face_range _ _).2 (face_range _ _).1 (face_range _ _).2⟩
  intro z y he
  rw [combine,pair,pair,
    value_outer r t b r.i (by simp [Triangle.team]) z y he,
    value_outer r t b r.j (by simp [Triangle.team]) z y he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
