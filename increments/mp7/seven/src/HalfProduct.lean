import HalfSplit

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
open Tilt
noncomputable section
variable {x y a b L D u : ℝ}

lemma product (S : Team) (f g : Player → ℝ) (h : Sep x y a b) (hl : x≤y)
    (hL : a*L=x^2) (hd : b*D=y^2) (hD : 0<D) (hU : D≤(1-x)^2)
    (hu : Range (L*D)) (he : a=∏ j∈S, f j)
    (hf : ∀ j∈S, Leg a (L*D) (f j) (g j))
    (hs : ∀ j∈S, x≤1/8+f j*(1-y))
    (hjoint : ∀ j∈S, ∀ k∈S, j≠k → x≤f j*f k*(1-y)+(1+f j)/8) :
    a*(8*(L*D))≤∏ j∈S, g j := by
  obtain ⟨ha,hp⟩ := h.size hl hL hd hu.lo
  have ha0 := h.hx.1.trans h.hx.2
  rcases lt_or_ge a (1/3) with hm|hm
  · have h1 := gain_prod S f g hu.fee.1 (fun j h => (hf j h).unit) (fun j h => (hf j h).tilt)
    rw [←he] at h1
    exact (mul_le_mul_of_nonneg_left (left_gain ha0 hm hu.lo hp) ha0).trans h1
  have hn : S.Nonempty := by
    by_contra! hh
    rw [hh,Finset.prod_empty] at he
    linarith only [ha,he]
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S f hn
  have hfi := hf i hi
  rw [←Finset.mul_prod_erase S f hi] at he
  rw [←Finset.mul_prod_erase S g hi]
  rcases (S.erase i).eq_empty_or_nonempty with h0|hn
  · rw [h0,Finset.prod_empty,mul_one] at he ⊢
    have ht : (1:ℝ)*(1+discount (L*D)*F 1+extra (1-1)*(1-1))≤1 := by norm_num [F,R]
    have h2 : x≤f i*1*(1-y)+(1+f i)/8 := by linarith only [hs i hi,hfi.unit.1]
    simpa only [mul_one] using merge h hl hm ha hL hd hD hU hu hp hfi (one _ _) hfi.unit.2
      ⟨zero_le_one,le_rfl⟩ (by simpa using he) h2 ht
  obtain ⟨j,hj,hmin'⟩ := Finset.exists_min_image _ f hn
  obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
  let T := (S.erase i).erase j
  have hst : T⊆S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  rw [←Finset.mul_prod_erase _ f hj,←mul_assoc] at he
  rw [←Finset.mul_prod_erase _ g hj,←mul_assoc (g i)]
  have h3 (k : Player) (hk : k∈T) : a≤(f k)^3 := by
    have hu' (l) (hl' : l∈T) := (hf l (hst hl')).unit
    have ht : (∏ l∈T, f l)≤f k := by
      rw [←Finset.mul_prod_erase T f hk]
      exact mul_le_of_le_one_right (hu' k hk).1 (Finset.prod_le_one
        (fun l hl' => (hu' l (Finset.mem_erase.mp hl').2).1)
        (fun l hl' => (hu' l (Finset.mem_erase.mp hl').2).2))
    have h1 := hmin k (hst hk)
    have h2 := hmin' k (Finset.mem_erase.mp hk).2
    rw [he,pow_succ,sq]
    exact mul_le_mul (mul_le_mul h1 h2 (hf j hjs).unit.1 (hu' k hk).1) ht
      (Finset.prod_nonneg fun l hl' => (hu' l hl').1) (mul_self_nonneg _)
  obtain ⟨ht,hg⟩ := small_product (S:=T) (f:=f) (g:=g) hu
    (fun k hk => hf k (hst hk)) ha.le h3
  exact merge h hl hm ha hL hd hD hU hu hp hfi (hf j hjs)
    (hmin j hjs) ht he (hjoint i hi j hjs hne.symm) hg

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
