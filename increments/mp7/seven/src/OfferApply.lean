import OfferList
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.PricePair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {s : Bool} {F G : Kernel}
  {u v a b c A B D q f g K M C z : ℝ}

def neg (r : Triangle) (t : Tab) (p : Bias) (s w : Bool) (a b c : ℝ) :=
  due a b c (back t p s r.teamᶜ) (Channel.u r t p s w) (Channel.v r t p s w)
    (Channel.jointPay r t p s w)

lemma offer (r : Triangle) (ht : Admissible t) (p : Bias) (s w : Bool)
    (hv : Validity A B a b c C (Combined.width r t p s w)) :
    (A*Channel.a r t p s s+B*Channel.a r t p s w)*neg r t p s w a b c ≤
      C*rest t p s r.team^2*(1-rest t p s r.team)^2 := by
  have H := Channel.mode r ht s w
  have he := Combined.width_sq r ht p s w
  have hu := (TwoHigh.geom (Soft.avg_unit p (binary_unit H.gx.1))
    (Soft.avg_unit p (binary_unit H.gy.1))).1
  let U := up A B (Combined.width r t p s w)
  let J := rest t p s r.team
  have h1 := pro hv hu H.gx.1 H.gy.1 (Combined.width_eq r ht p s w)
  have hP : Uses (internal r.teamᶜ)ᶜ
      (premium A B (Channel.L r t s w) (Channel.R r t s w)) := by
    intro x y hx
    dsimp only [premium,pair,Channel.L,Channel.R]
    rw [H.private.1 x y hx,H.private.2 x y hx]
  have hQ : Uses (internal r.teamᶜ)ᶜ
      (rebate a b c (Channel.L r t s w) (Channel.R r t s w)) := by
    intro x y hx
    dsimp only [rebate,Channel.L,Channel.R]
    rw [H.private.1 x y hx,H.private.2 x y hx]
  have hh : A*Channel.a r t p s s+B*Channel.a r t p s w≤U*J^2 := by
    have h := TwoHigh.push (r:=r) h1 hv.nonneg hP t s
    rw [plus_val] at h
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (TwoHigh.a_less r ht p s s) hv.pos) (le_refl _)) h
  have h0 (j : Bool) : 0≤Channel.a r t p s j := by
    have hj := Channel.mode r ht s j
    exact avg_nonneg (fun z => mul_nonneg (mul_nonneg (hj.gx.range z).1
      (hj.gy.range z).1) (raw_nn _ _ _ z)) _
  have hn := add_nonneg (mul_nonneg hv.pos (h0 s)) (mul_nonneg hv.rise (h0 w))
  have ht' : 0≤C*J^2*(1-J)^2 := mul_nonneg (mul_nonneg hv.bound.le (sq_nonneg _)) (sq_nonneg _)
  rcases le_total (neg r t p s w a b c) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hn h).trans ht'
  rcases hv.nonneg.eq_or_lt with h2|h2
  · have hv0 : U=0 := h2.symm
    rw [hv0,zero_mul] at hh
    exact (mul_nonpos_of_nonpos_of_nonneg hh h).trans ht'
  have hy := anti hv hu H.gx.1 H.gy.1 (H.independent p) he h2
  have hl : neg r t p s w a b c ≤ C/U*(1-J)^2 := by
    have hp := TwoHigh.push (r:=r) hy (div_nonneg hv.bound.le h2.le) hQ t (!s)
    rw [minus_val,rest_flip _ _ _ r.team_card] at hp
    exact hp
  have hx : 0<U := h2
  refine (mul_le_mul hh hl h (mul_nonneg hx.le (sq_nonneg _))).trans_eq ?_
  change _=C*J^2*(1-J)^2
  field_simp

theorem offers (r : Triangle) (ht : Admissible t) (p : Bias) (s : Bool) :
    let R := rest t p s r.team
    let X := Channel.a r t p s s
    (100*X+231*Channel.a r t p s (!s))*neg r t p s (!s) 4 2 1 ≤ 400*R^2*(1-R)^2 ∧
    X*neg r t p s s 6 3 2 ≤ 2*R^2*(1-R)^2 ∧
    50*X*neg r t p s s 7 3 2 ≤ 101*R^2*(1-R)^2 := by
  have hh (j : Bool) : Combined.width r t p s j∈Set.Icc (0:ℝ) 1 :=
    (TwoHigh.geom (Soft.avg_unit p (binary_unit (Channel.mode r ht s j).gx.1))
      (Soft.avg_unit p (binary_unit (Channel.mode r ht s j).gy.1))).1
  dsimp only
  refine ⟨offer r ht p s (!s) (menus (hh _)).1,?_,?_⟩
  · simpa only [zero_mul,one_mul,zero_add] using offer r ht p s s (menus (hh _)).2.1
  simpa only [zero_mul,zero_add] using offer r ht p s s (menus (hh _)).2.2


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.PricePair
