import TeamRelabel

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open Bundles.Profile (Incidence)
open Bundles.Chain (Three Linkable)
noncomputable section
variable {n m : ℕ} {p : Die n → I} {S : Finset (Fin n)}
  {i j x y : Fin n}

lemma link_eq {a b : Links p S} {u v : Fin n}
    (ha : a.val.val={u,v}) (hb : b.val.val={u,v}) : a=b :=
  Subtype.ext (Subtype.ext (ha.trans hb.symm))

lemma companion (_hi : i∈S) (hj : j∈S) (hij : Adj p i j) (hd : (adjSet p S i).card=2) :
    ∃ x∈S, x≠j ∧ Adj p i x ∧ adjSet p S i={x,j} := by
  obtain ⟨x,hne,he⟩ := Bundles.Profile.second hd (mem_adjSet.mpr ⟨hj,hij⟩)
  obtain ⟨hx,ha⟩ := mem_adjSet.mp (show x∈adjSet p S i by rw [he];simp)
  exact ⟨x,hx,hne.symm,ha,he.trans (Finset.pair_comm _ _)⟩

namespace Labelling
variable (L : Labelling p S m)

lemma two {a b : Links p S} (hne : a≠b) {k : Fin m} (hk : L.v k=i)
    (ha : a.val.val={i,x}) (hb : b.val.val={i,j}) (hd : adjSet p S i={x,j}) :
    Incidence L.e k ![a,b] := by
  constructor
  · intro c d he
    fin_cases c <;> fin_cases d <;> first | rfl | exact (hne he).elim | exact (hne he.symm).elim
  intro f
  rw [L.incident,hk]
  constructor
  · intro hf
    obtain ⟨u,hu,he⟩ := Bundles.Profile.second f.val.property hf
    obtain ⟨h0,h1⟩ := Finset.mem_filter.mp f.property
    have hu' : u∈f.val.val := by rw [he];simp
    have hh : u∈adjSet p S i := mem_adjSet.mpr ⟨h1 hu',f.val,h0,hf,hu',hu⟩
    rw [hd,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact ⟨0,link_eq ha he⟩
    exact ⟨1,link_eq hb he⟩
  rintro ⟨l,rfl⟩
  fin_cases l
  · change i∈a.val.val
    rw [ha];simp
  change i∈b.val.val
  rw [hb];simp

include L in
theorem chain (t : Table n) (hd : DenseOn p S) (hi : i∈S) (hj : j∈S)
    (hij : Adj p i j) (hx : x∈S) (hy : y∈S) (hxi : Adj p i x) (hyj : Adj p j y)
    (h1 : adjSet p S i={x,j}) (h2 : adjSet p S j={y,i})
    (hxj : x≠j) (hyi : y≠i) (hxy : x≠y) :
    ∃ (q : Die m → I) (u : Table m), (live q).card < (liveIn p S).card ∧
      col p t S true≤headPoly q u ∧ col p t S false≤tailPoly q u := by
  obtain ⟨a,ha⟩ := has_edge hi hx hxi
  obtain ⟨b,hb⟩ := has_edge hi hj hij
  obtain ⟨c,hc⟩ := has_edge hj hy hyj
  have hab : a≠b := by
    rintro e
    have h : x∈a.val.val := by rw [ha];simp
    rw [e,hb] at h
    simp [hxi.ne.symm,hxj] at h
  have hac : a≠c := by
    rintro e
    have h : x∈a.val.val := by rw [ha];simp
    rw [e,hc] at h
    simp [hxy,hxj] at h
  have hbc : b≠c := by
    rintro e
    have h : i∈b.val.val := by rw [hb];simp
    rw [e,hc] at h
    simp [hij.ne,hyi.symm] at h
  let s : Three (Links p S) := ⟨a,b,c,hab,hac,hbc⟩
  obtain ⟨k,hk⟩ := L.vertex hi
  obtain ⟨l,hl⟩ := L.vertex hj
  obtain ⟨u,hu⟩ := L.vertex hx
  obtain ⟨v,hv⟩ := L.vertex hy
  have huv : u≠v := fun h => hxy (hu.symm.trans ((congrArg L.v h).trans hv))
  let d : Die m := ⟨{u,v},Finset.card_pair huv⟩
  have hs : Linkable s L.e Finset.univ d := by
    intro z _ hz
    change z∉(L.e b).val at hz
    rw [L.incident,hb] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
    change ((z∈(L.e a).val ∨ z∈(L.e c).val) → z∈({u,v} : Finset (Fin m))) ∧
      ¬(z∈(L.e a).val ∧ z∈(L.e c).val)
    simp only [L.incident,ha,hc,Finset.mem_insert,Finset.mem_singleton,hz.1,hz.2,false_or]
    constructor
    · exact fun h => h.imp (fun e => L.inj (e.trans hu.symm)) (fun e => L.inj (e.trans hv.symm))
    exact fun h => hxy (h.1.symm.trans h.2)
  obtain ⟨p₀,t₀,ht,hp,hh,ht'⟩ := L.reduce hd t
  have hi' := L.two hab hk ha hb h1
  have hj' := L.two hbc.symm hl hc (hb.trans (Finset.pair_comm _ _)) h2
  obtain ⟨q,t',hq,hH,hT⟩ := Bundles.Chain.binary s ht L.edges hp (L.backup hd) hi' hj' hs
  exact ⟨q,t',by simpa [Links] using hq,hh.trans hH,ht'.trans hT⟩
end Labelling

theorem shorten (t : Table n) (hd : DenseOn p S) (hi : i∈S) (hj : j∈S)
    (hij : Adj p i j) (hx : x∈S) (hy : y∈S) (hxi : Adj p i x) (hyj : Adj p j y)
    (h1 : adjSet p S i={x,j}) (h2 : adjSet p S j={y,i})
    (hxj : x≠j) (hyi : y≠i) (hxy : x≠y) :
    ∃ (q : Die n → I) (u : Table n) (U : Finset (Fin n)), U.card=S.card ∧
      (liveIn q U).card < (liveIn p S).card ∧
      col p t S true≤col q u U true ∧ col p t S false≤col q u U false := by
  obtain ⟨L⟩ := labelling_exists p S
  obtain ⟨q,u,hq,hH,hT⟩ := L.chain t hd hi hj hij hx hy hxi hyj h1 h2 hxj hyi hxy
  have hm : S.card≤n := by simpa using Finset.card_le_univ S
  obtain ⟨p',t',U,hU,hp,hcol⟩ := embed_to_n hm q u
  exact ⟨p',t',U,hU,hp.trans_lt hq,hH.trans_eq (hcol true).symm,hT.trans_eq (hcol false).symm⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
