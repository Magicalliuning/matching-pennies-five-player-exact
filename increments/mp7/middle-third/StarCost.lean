import Universal
namespace SharedDice.Universal
open OMA.S_matching_pennies_pairwise_shared_dice OMA.R_matching_pennies_pairwise_shared_dice_R1
open SharedDice.Certificate.Majority Finset
open scoped Classical
noncomputable section
variable {E J : Type} [Fintype E] [Fintype J]

def put (x : E → Bit) (e f h : E) (a b c : Bit) (i : E) :=
  if i=e then a else if i=f then b else if i=h then c else x i

def Cert (p : E → ℝ) (u : J → E) (f : (E → Bit) → ℝ) (c : J → ℝ) (b : Bit) (A : ℝ) :=
  ∀ s : Finset J, ev p (fun x => if ∀ j∈s, x (u j)=b then pick b (f x) else 0) ≤
    A*∏ j∈s, Real.sqrt (coin (c j) b)

lemma coin_mid (b : Bit) {x : ℝ} (hx : Mid x) : Mid (coin x b) := by
  unfold coin
  split
  · exact flip hx
  exact hx

lemma skew_coin (b : Bit) (x : ℝ) : coin (skew x) b=skew (coin x b) := by
  unfold coin skew
  split <;> ring

omit [Fintype E] in
lemma place (x : E → Bit) (d e f : E) (h1 : d≠e) (h2 : d≠f) (h3 : e≠f)
    (a b c : Bit) : put x d e f a b c d=a ∧ put x d e f a b c e=b ∧ put x d e f a b c f=c := by
  simp [put,h1.symm,h2.symm,h3.symm]

lemma triple_cost {p : E → ℝ} {u : J → E} {f : (E → Bit) → ℝ}
    (hp : p∈Set.Icc 0 1) (hu : Function.Injective u) (i j k : J)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : Mid (p (u i))) (hj : Mid (p (u j))) (hk : Mid (p (u k)))
    (hf : ∀ x, f x=vote (x (u i)) (x (u j)) (x (u k))) (b : Bit) :
    let c := fun l => if l∈({i,j,k}:Finset J) then skew (p (u l)) else p (u l)
    Cert p u f c b (cap (coin (p (u i)) b) (coin (p (u j)) b) (coin (p (u k)) b)) := by
  intro c
  have hi' := coin_mid b hi
  have hj' := coin_mid b hj
  have hk' := coin_mid b hk
  refine DiceHub.prune (f:=f) (p:=p) (u:=u) (c:=c) (b:=b)
    (A:=cap (coin (p (u i)) b) (coin (p (u j)) b) (coin (p (u k)) b))
    hp hu {i,j,k} ?_ (fun l hl => if_neg hl) (cap_nn hi' hj' hk') ?_
  · intro x y h
    rw [hf,hf,h i (by simp),h j (by simp),h k (by simp)]
  intro t ht
  let F := fun x : E → Bit =>
    if ∀ l∈t, x (u l)=b then pick b (f x) else 0
  let sel : Sel := (decide (i∈t),decide (j∈t),decide (k∈t))
  let a := coin (p (u i)) b
  let d := coin (p (u j)) b
  let e := coin (p (u k)) b
  have ho (x : E → Bit) (l m n : Bit) :
      F (put x (u i) (u j) (u k) l m n)=take b sel l m n := by
    obtain ⟨h1,h2,h3⟩ := place x _ _ _ (hu.ne hij) (hu.ne hik) (hu.ne hjk) l m n
    have hh : (∀ z∈t, put x (u i) (u j) (u k) l m n (u z)=b) ↔
        (i∈t → l=b) ∧ (j∈t → m=b) ∧ (k∈t → n=b) := by
      constructor
      · intro h
        exact ⟨fun hi => h1.symm.trans (h i hi),fun hj => h2.symm.trans (h j hj),
          fun hk => h3.symm.trans (h k hk)⟩
      rintro ⟨hl,hm,hn⟩ z hz
      rcases (show z=i ∨ z=j ∨ z=k by simpa using ht hz) with rfl|rfl|rfl
      · exact h1.trans (hl hz)
      · exact h2.trans (hm hz)
      exact h3.trans (hn hz)
    simp only [F,hh,take,sel,decide_eq_true_eq,hf,h1,h2,h3]
  have he : ev p F=mass3 a d e sel.1 sel.2.1 sel.2.2 := by
    have hs : ev p F=ev p (fun x =>
        ∑ l : Bit, ∑ m : Bit, ∑ n : Bit, coin (p (u i)) l * coin (p (u j)) m * coin (p (u k)) n *
          F (put x (u i) (u j) (u k) l m n)) :=
      DiceResample.resample p _ _ _ (hu.ne hij) (hu.ne hik) (hu.ne hjk) F
    rw [hs]
    simp only [ho,eight]
    exact DiceFinner.weighted_const (fun e => coin (p e))
      (fun d => by simp [Fin.sum_univ_two,coin]) _
  have he' : (∏ v∈t, Real.sqrt (coin (c v) b))=Real.sqrt (denom a d e sel.1 sel.2.1 sel.2.2) := by
    have ht' : ({i,j,k}:Finset J).filter (·∈t)=t := by
      ext v
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨ht h,h⟩⟩
    have hn (v : J) (hv : v∈({i,j,k}:Finset J)) : coin (c v) b=skew (coin (p (u v)) b) := by
      unfold c
      rw [if_pos hv,skew_coin]
    conv_lhs => arg 1;rw [←ht']
    rw [prod_filter,prod_insert (by simp [hij,hik]),prod_insert (by simp [hjk]),prod_singleton,
      hn i (by simp),hn j (by simp),hn k (by simp)]
    have ha := (window hi').1
    have hd := (window hj').1
    simp only [denom,sel,decide_eq_true_eq,a,d,e]
    have op (u v w : ℝ) (hu : 0≤u) (hv : 0≤v) :
        Real.sqrt u*(Real.sqrt v*Real.sqrt w)=Real.sqrt (u*v*w) := by
      rw [Real.sqrt_mul (mul_nonneg hu hv),Real.sqrt_mul hu,mul_assoc]
    split_ifs <;> (try simp only [one_mul,mul_one]) <;>
      first | rfl | exact Real.sqrt_one.symm | exact (Real.sqrt_mul ha.le _).symm |
        exact (Real.sqrt_mul hd.le _).symm | exact op _ _ _ ha.le hd.le
  change ev p F ≤ _ * ∏ v∈t, Real.sqrt (coin (c v) b)
  rw [he,he']
  exact fee hi' hj' hk' _ _ _

end
end SharedDice.Universal
