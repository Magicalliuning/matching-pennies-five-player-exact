import PetalCompare
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack

/-! Exact simultaneous checks of bounded natural coefficients. -/
def line (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range n, f i*B^i
def bit (w : ℕ) : ℕ := 1 <<< w
def base (w : ℕ) : ℕ := bit (w+1)
def mask (w n : ℕ) := bit w * ((bit ((w+1)*n)-1)/(base w-1))

lemma bit_eq (w : ℕ) : bit w=2^w := by rw [bit,Nat.shiftLeft_eq,one_mul]
lemma bit_pos (w : ℕ) : 0 < bit w := by rw [bit_eq];positivity
lemma base_eq (w : ℕ) : base w=2^(w+1) := bit_eq _
lemma base_bit (w : ℕ) : base w=bit w*2 := by rw [base_eq,bit_eq,pow_succ]
lemma base_pos (w : ℕ) : 1 < base w := by rw [base_bit];have h:=bit_pos w;omega

lemma mask_eq (w n : ℕ) : mask w n=line (base w) n (fun _ => bit w) := by
  unfold mask line
  rw [←Finset.mul_sum,bit_eq ((w+1)*n),pow_mul,←base_eq]
  have hb := base_pos w
  have he := geom_sum_mul_add (base w-1) n
  rw [Nat.sub_add_cancel hb.le] at he
  rw [←he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hb)]

variable {B i n w : ℕ} {f g : ℕ → ℕ}

lemma line_succ (B n : ℕ) (f : ℕ → ℕ) :
    line B (n+1) f=f 0+B*line B n (fun j => f (j+1)) := by
  unfold line
  rw [Finset.sum_range_succ',Finset.mul_sum,pow_zero,mul_one,add_comm]
  apply congrArg (f 0 + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ];ring

lemma lookup (hb : 0 < B) (h : ∀ k < n, f k < B) (hi : i<n) :
    (line B n f/B^i)%B=f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [line_succ,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h _ hi)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [line_succ,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (h 0 (by omega)),zero_add]
      exact ih (f:=fun j => f (j+1)) (fun j hj => h _ (by omega)) (by omega)

lemma top_bit (h : ∀ k < n, f k < base w) (hi : i<n) :
    (line (base w) n f).testBit (w+(w+1)*i)=(f i).testBit w := by
  have hh := lookup (lt_trans Nat.zero_lt_one (base_pos w)) h hi
  rw [←hh,base_eq w,←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp

def accepts (w n left right : ℕ) : Bool :=
  let z := mask w n
  ((left+z-right) &&& z) == z

theorem digits (hf : ∀ k < n, f k < bit w) (hg : ∀ k < n, g k < bit w)
    (hc : accepts w n (line (base w) n f) (line (base w) n g)=true)
    (hi : i<n) : g i ≤ f i := by
  let t := fun k => f k+bit w-g k
  have ht (k) (hk : k<n) : t k < base w := by
    unfold t
    rw [base_bit]
    have h := hf k hk
    omega
  have he : line (base w) n f + mask w n - line (base w) n g = line (base w) n t := by
    rw [mask_eq]
    have hu : line (base w) n f + line (base w) n (fun _ => bit w) =
        line (base w) n t + line (base w) n g := by
      unfold line
      rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have h := hg k (Finset.mem_range.mp hk)
      rw [←add_mul,←add_mul,Nat.sub_add_cancel (h.le.trans (Nat.le_add_left _ _))]
    rw [hu,Nat.add_sub_cancel]
  have hd : ∀ _k < n, bit w < base w := by
    intro _ _
    rw [base_bit]
    have h := bit_pos w
    omega
  have hm : (mask w n).testBit (w+(w+1)*i)=true := by
    rw [mask_eq,top_bit (f:=fun _ => bit w) hd hi,bit_eq,Nat.testBit_two_pow]
    simp
  have hw : ((line (base w) n f + mask w n - line (base w) n g) &&& mask w n)=mask w n :=
    eq_of_beq hc
  have heq := congrArg (fun z : ℕ => z.testBit (w+(w+1)*i)) hw
  change Nat.testBit _ _ = Nat.testBit _ _ at heq
  rw [he,Nat.testBit_and,hm,top_bit ht hi] at heq
  by_contra! hn
  have hh : t i < 2^w := by rw [←bit_eq];unfold t;have h := bit_pos w;omega
  rw [Nat.testBit_lt_two_pow hh] at heq
  contradiction

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pack
