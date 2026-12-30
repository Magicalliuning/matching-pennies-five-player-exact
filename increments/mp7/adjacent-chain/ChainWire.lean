import ChainAvg
import Rewire

/-! Join the two outer endpoints, leaving the middle die on its original
pair. The new shared observation is a selector and can be placed on an
already occupied link. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
open BinaryReduction (I Table)
open BinaryReduction.Rigidity (live)
open SignedPair (col)
noncomputable section
variable {ι : Type} [DecidableEq ι] (s : Three ι) (b : Bool)
  {F G : Kernel ι} {n : ℕ} {e : ι → Die n} {S : Finset (Fin n)} {d : Die n}

def Linkable (s : Three ι) (e : ι → Die n) (S : Finset (Fin n)) (d : Die n) :=
  ∀ i∈S, i∉(e s.m).val →
    ((i∈(e s.l).val ∨ i∈(e s.r).val) → i∈d.val) ∧
    ¬(i∈(e s.l).val ∧ i∈(e s.r).val)

def redirect (s : Three ι) (e : ι → Die n) (d : Die n) : ι → Die n :=
  fun j => if j=s.l ∨ j=s.r then d else e j

lemma high_pos {x : Roll ι} (h : 0<high s b F x) :
    x s.l=b ∧ x s.m=b ∧ 0<F (put s b x true true true) := by
  unfold high single at h
  split at h
  · next hh =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    exact ⟨hh.1,hh.2,h⟩
  exact (lt_irrefl _ h).elim

lemma low_pos {y : Roll ι} (h : 0<low s b G y) :
    y s.m≠b ∧ any (slice s b G y) ∧ (y s.l=b → both (slice s b G y)) := by
  unfold low rest at h
  split at h
  · next hh => simpa using hh
  exact (lt_irrefl _ h).elim

lemma pick {y : Roll ι} (h : 0<low s b G y) {P Q : Prop} (hn : ¬(P∧Q))
    (ha : P∨Q → y s.l=b) :
    ∃ i j k, 0<G (put s b y i j k) ∧ (P → i=true) ∧ (Q → k=true) := by
  obtain ⟨_,h0,h1⟩ := low_pos s b h
  by_cases hp : P
  · obtain ⟨j,k,hg⟩ := (h1 (ha (.inl hp))).1
    exact ⟨true,j,k,hg,fun _ => rfl,fun hq => (hn ⟨hp,hq⟩).elim⟩
  by_cases hq : Q
  · obtain ⟨i,j,hg⟩ := (h1 (ha (.inr hq))).2
    exact ⟨i,j,true,hg,fun h => (hp h).elim,fun _ => rfl⟩
  obtain ⟨i,j,k,hg⟩ := h0
  exact ⟨i,j,k,hg,fun h => (hp h).elim,fun h => (hq h).elim⟩

theorem separates (hs : Linkable s e S d) (h : Resolves e S F G) :
    Resolves (redirect s e d) S (high s b F) (low s b G) := by
  intro x y hx hy i hi
  obtain ⟨hl,hm,hx'⟩ := high_pos s b hx
  by_contra! he
  have hout : i∉(e s.m).val := by
    intro h0
    have eq := he s.m (by simpa [redirect,s.lm.symm,s.mr] using h0)
    exact (low_pos s b hy).1 (eq.symm.trans hm)
  obtain ⟨hcov,hn⟩ := hs i hi hout
  obtain ⟨u,v,w,hy',hu,hw⟩ := pick s b hy hn (fun hv =>
    (he s.l (by simpa [redirect] using hcov hv)).symm.trans hl)
  obtain ⟨j,hj,hne⟩ := h _ _ hx' hy' i hi
  apply hne
  by_cases h1 : j=s.l
  · subst j
    rw [put_l,put_l,hu hj]
  by_cases h2 : j=s.m
  · exact (hout (h2 ▸ hj)).elim
  by_cases h3 : j=s.r
  · subst j
    rw [put_r,put_r,hw hj]
  rw [put_else _ _ _ _ _ _ h1 h2 h3,put_else _ _ _ _ _ _ h1 h2 h3]
  exact he j (by simpa [redirect,h1,h3] using hj)

omit [DecidableEq ι] in
lemma opposite (h : Resolves e S F G) : Resolves e S G F := by
  intro y x hy hx i hi
  obtain ⟨j,hj,hn⟩ := h x y hx hy i hi
  exact ⟨j,hj,hn.symm⟩

variable [Fintype ι]

lemma smaller (e : ι → Die n) (d : Die n) :
    (Finset.univ.image (redirect s e d)).card < Fintype.card ι := by
  rw [←Finset.card_univ]
  refine Finset.card_image_le.lt_of_ne fun h => ?_
  exact s.lr (Finset.card_image_iff.mp h (Finset.mem_univ s.l) (Finset.mem_univ s.r)
    (by simp [redirect]))

theorem compress (p : Bias ι) (hs : Linkable s e S d) (h : Resolves e S F G)
    (hF : ∀ x,F x≤1) (hG : ∀ x,G x≤1) (hr : Rule s b F G ∨ Rule s b G F) :
    ∃ (q : Bias (Die n)) (t : Table n), (live q).card<Fintype.card ι ∧
      avg p F≤col q t S true ∧ avg p G≤col q t S false := by
  rcases hr with hr|hr
  · obtain ⟨h1,h2⟩ := gain s b p hr hG
    obtain ⟨q,t,hq,hx,hy⟩ := rewire (bias s b p) (separates s b hs h)
      (high_le s b hF) (low_le s b G)
    exact ⟨q,t,(Finset.card_le_card hq).trans_lt (smaller s e d),h1.trans hx,h2.trans hy⟩
  obtain ⟨h1,h2⟩ := gain s b p hr hF
  obtain ⟨q,t,hq,hx,hy⟩ := rewire (bias s b p)
    (opposite (separates s b hs (opposite h))) (low_le s b F) (high_le s b hG)
  exact ⟨q,t,(Finset.card_le_card hq).trans_lt (smaller s e d),h2.trans hx,h1.trans hy⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Chain
