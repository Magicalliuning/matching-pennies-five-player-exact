import InfoWeight

/-! Retain the information cost of changing every edge bias when
charging for the detached pairs. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity SignedPair
noncomputable section
variable {n k : ℕ} {P Q : Outcome n → ℝ} {p : Die n → I}
  {a s c : ℝ} {S : Finset (Fin n)} {t : Table n}

def post (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool) :=
  cond (mass p) (unanimous t S b)

lemma vote (ht : Admissible t) (b : Bool) (x : Outcome n) (i : Fin n) :
    face b (Information.row t i x)=0 ∨ face b (Information.row t i x)=1 := by
  unfold Information.row
  rcases ht.2 i (fun d => x d.val) with h|h <;> cases b <;> simp [face,h]

lemma certain (ht : Admissible t) (S : Finset (Fin n)) (b : Bool) (x : Outcome n) :
    unanimous t S b x=0 ∨ unanimous t S b x=1 := by
  by_cases hh : ∃ i∈S, face b (Information.row t i x)=0
  · obtain ⟨i,hi,he⟩ := hh
    exact .inl (Finset.prod_eq_zero hi he)
  push Not at hh
  exact .inr (Finset.prod_eq_one fun i hi => (vote ht b x i).resolve_left (hh i hi))

lemma post_data (ht : Admissible t) {b : Bool} (h : 0<col p t S b) :
    Law (post p t S b) ∧ Supported (post p t S b) (mass p) ∧
    (∀ x, 0<post p t S b x → unanimous t S b x=1) ∧
    kl (post p t S b) (mass p)= -Real.log (col p t S b) :=
  normalize (mass_law p) (certain ht S b) h

lemma post_hits (ht : Admissible t) (ha : 0<col p t S true) (hb : 0<col p t S false) :
    Hits S (post p t S true) (post p t S false) := by
  intro x hx y hy i hi
  have h1 : face true (Information.row t i x)=1 := by
    apply (vote ht true x i).resolve_left
    intro he
    exact zero_ne_one ((show unanimous t S true x=0 from Finset.prod_eq_zero hi he).symm.trans
      ((post_data ht ha).2.2.1 x hx))
  have h2 : face false (Information.row t i y)=1 := by
    apply (vote ht false y i).resolve_left
    intro he
    exact zero_ne_one ((show unanimous t S false y=0 from Finset.prod_eq_zero hi he).symm.trans
      ((post_data ht hb).2.2.1 y hy))
  by_contra! hn
  have he : Information.row t i x ≤ Information.row t i y := by
    apply ht.1 i
    intro d
    change x d.val≤y d.val
    cases h : x d.val
    · exact Bool.false_le _
    have hh := hn d.val d.property h
    cases h' : y d.val <;> simp [h'] at hh ⊢
  have hu : (Information.row t i x:ℝ)≤(Information.row t i y:ℝ) := he
  simp only [face,Bool.false_eq_true,↓reduceIte] at h1 h2
  linarith only [h1,h2,hu]

def rebate (p : Die n → I) (P Q : Outcome n → ℝ) (s : ℝ) :=
  ∑ e, kl (mixLaw (marginal P e) (marginal Q e) s) (prob (p e))

lemma account (ht : Admissible t) (ha : 0<col p t S true) (hb : 0<col p t S false)
    (s : ℝ) :
    -mix s (Real.log (col p t S true)) (Real.log (col p t S false)) =
    potential (post p t S true) (post p t S false) s +
      rebate p (post p t S true) (post p t S false) s := by
  obtain ⟨hp,hu,_,h₁⟩ := post_data ht ha
  obtain ⟨hq,hv,_,h₂⟩ := post_data ht hb
  have he := Information.split hp hq hu hv s
  rw [h₁,h₂] at he
  unfold rebate mix at *
  linarith only [he]

lemma budget (hn : 2≤n) (hk : n=S.card+2*k)
    (ht : Admissible t) (ha : 0<col p t S true) (hb : 0<col p t S false) :
    ∃ s∈Set.Icc (0:ℝ) 1,
      mix s (Real.log (col p t S true)) (Real.log (col p t S false)) - k*bitEntropy s +
      rebate p (post p t S true) (post p t S false) s ≤ Real.log (value n) := by
  obtain ⟨s,hs,h⟩ := charge_necessary (post_data ht ha).1 (post_data ht hb).1
    (post_hits ht ha hb) hn hk
  unfold price at h
  exact ⟨s,hs,by linarith only [h,account ht ha hb s]⟩

def binaryLaw (s : ℝ) (b : Bool) := if b then s else 1-s

lemma binary_kl (s r : ℝ) :
    kl (binaryLaw s) (binaryLaw r)=
      -bitEntropy s - mix s (Real.log r) (Real.log (1-r)) := by
  simp only [kl,binaryLaw,Fintype.sum_bool,bitEntropy,mix,Bool.false_eq_true,↓reduceIte]
  ring

lemma bin_nonneg (hs : s∈Set.Icc (0:ℝ) 1) (ha : a∈Set.Ioo (0:ℝ) 1) :
    0≤kl (binaryLaw s) (binaryLaw a) := by
  have he (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) : Law (binaryLaw x) := bit_law ⟨x,hx⟩
  apply kl_nonneg (he _ hs) (he _ (Set.Ioo_subset_Icc_self ha))
  intro b _
  cases b
  · exact sub_pos.mpr ha.2
  exact ha.1

lemma odds {x y : ℝ} (hx : 0<x) (hy : 0<y) (s : ℝ) :
    mix s (Real.log x) (Real.log y)-bitEntropy s =
      Real.log (x*y/(x+y))+kl (binaryLaw s) (binaryLaw (y/(x+y))) := by
  have h := add_pos hx hy
  rw [binary_kl,show 1-y/(x+y)=x/(x+y) by field_simp;ring,
    Real.log_div (mul_pos hx hy).ne' h.ne',Real.log_mul hx.ne' hy.ne',
    Real.log_div hy.ne' h.ne',Real.log_div hx.ne' h.ne']
  unfold mix
  ring

theorem pair_budget (hn : 2≤n) (hk : n=S.card+2)
    (ht : Admissible t) (ha : 0<col p t S true) (hb : 0<col p t S false) :
    let X := col p t S true
    let Y := col p t S false
    ∃ s∈Set.Icc (0:ℝ) 1,
      kl (binaryLaw s) (binaryLaw (Y/(X+Y))) +
        rebate p (post p t S true) (post p t S false) s ≤
          Real.log (value n)-Real.log (X*Y/(X+Y)) := by
  obtain ⟨s,hs,h⟩ := budget (k:=1) hn (by omega) ht ha hb
  rw [Nat.cast_one,one_mul,odds ha hb] at h
  exact ⟨s,hs,by linarith only [h]⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
