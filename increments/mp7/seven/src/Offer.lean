import JoinedCost
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.PricePair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {s : Bool} {F G : Kernel}
  {u v a b c A B D q f g K M C z : ℝ}

def up (A B u : ℝ) := max (A+B*u^2) ((A+B)*u)
def total (a b c u : ℝ) := a-2*(a-b)*u+(a-2*b+c)*u^2
def middle (a b u : ℝ) := a+(2*b-a)*u
def after (a b c f g : ℝ) := a-(a-b)*(f+g)+(a-2*b+c)*(f*g)

structure Good (v a b c C u : ℝ) : Prop where
  top : v*(a*(1-u))≤C
  mid : (1-u)*(v*middle a b u)^2≤(1+u)*C^2
  all : v*total a b c u≤C

structure Validity (A B a b c C u : ℝ) : Prop where
  pos : 0≤A
  rise : 0≤B
  ab : b≤a
  bc : c≤b
  nn : 0≤c
  bound : 0<C
  first : Good (A+B*u^2) a b c C u
  second : Good ((A+B)*u) a b c C u

lemma Validity.choose (H : Validity A B a b c C u) :
    Good (up A B u) a b c C u := by
  unfold up
  rcases le_total (A+B*u^2) ((A+B)*u) with h|h
  · rw [max_eq_right h];exact H.second
  rw [max_eq_left h];exact H.first

lemma Validity.nonneg (H : Validity A B a b c C u) : 0≤up A B u :=
  le_max_of_le_left (add_nonneg H.pos (mul_nonneg H.rise (sq_nonneg u)))

lemma bright (H : Validity A B a b c C u) (hu : u∈Set.Icc (0:ℝ) 1)
    (hq : q∈Set.Icc (0:ℝ) 1) (hD : 0≤D)
    (h1 : D≤(A+B)*q) (h2 : D≤A*q+B*u^2) :
    D^2≤q*up A B u^2 := by
  have hx := pow_le_pow_left₀ (mul_nonneg (add_nonneg H.pos H.rise) hu.1)
    (le_max_right (A+B*u^2) ((A+B)*u)) 2
  have hy := pow_le_pow_left₀ (add_nonneg H.pos (mul_nonneg H.rise (sq_nonneg u)))
    (le_max_left (A+B*u^2) ((A+B)*u)) 2
  have hv : ((A+B)*u^2)^2≤u^2*up A B u^2 := by
    unfold up
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg u)]
  rcases le_total q (u^2) with he|he
  · exact chord (r:=A+B) (s:=0) hq.1 he (by simp) (by simpa using hv) hD (by simpa using h1)
  apply chord (r:=A) (s:=B*u^2) he hq.2 _ _ hD h2
  · linarith only [hv]
  simpa only [mul_one,one_mul,up] using hy

lemma corners (H : Validity A B a b c C u) (hu : u∈Set.Icc (0:ℝ) 1)
    (hf : f∈Set.Icc (0:ℝ) 1) (hg : g∈Set.Icc (0:ℝ) 1) (he : u^2=f*g)
    (hv : 0<up A B u) :
    let P := (1-f)*(1-g)
    let Q := 1-f*g
    let N := C/up A B u
    (a*P)^2 ≤ P*N^2 ∧
    (b*Q+(a-b)*P)^2 ≤ Q*N^2 ∧
    after a b c f g ^ 2 ≤ 1*N^2 := by
  have h0 := sub_nonneg.mpr hu.2
  have hp := mul_nonneg (sub_nonneg.mpr hf.2) (sub_nonneg.mpr hg.2)
  have hq := sub_nonneg.mpr (mul_le_one₀ hf.2 hg.1 hg.2)
  have ht := H.nn.trans H.bc
  have ha := ht.trans H.ab
  have hab := sub_nonneg.mpr H.ab
  have hx := Combined.mix_geometric hf.1 hg.1 he.le
  have hh : (1-f)*(1-g)≤(1-u)^2 := by linarith only [hx,he]
  have hc := H.choose
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have h1 : a*(1-u)≤C/up A B u := (le_div_iff₀ hv).mpr (by linarith only [hc.top])
    have h2 := pow_le_pow_left₀ (mul_nonneg ha h0) h1 2
    have h3 : a^2*((1-f)*(1-g))≤(C/up A B u)^2 := by
      linarith only [h2,mul_le_mul_of_nonneg_left hh (sq_nonneg a)]
    linarith only [mul_le_mul_of_nonneg_right h3 hp]
  · have h1 : b*(1-f*g)+(a-b)*((1-f)*(1-g))≤(1-u)*middle a b u := by
      unfold middle
      linarith only [mul_le_mul_of_nonneg_left hh hab,congrArg (fun y => b*y) he]
    apply (pow_le_pow_left₀ (add_nonneg (mul_nonneg ht hq) (mul_nonneg hab hp)) h1 2).trans
    rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos hv 2)]
    rw [←he]
    linarith only [mul_le_mul_of_nonneg_left hc.mid h0]
  have h1 : 0≤after a b c f g := by
    unfold after
    linarith only [mul_nonneg ha hp,mul_nonneg ht (mul_nonneg hf.1 (sub_nonneg.mpr hg.2)),
      mul_nonneg ht (mul_nonneg hg.1 (sub_nonneg.mpr hf.2)),
      mul_nonneg H.nn (mul_nonneg hf.1 hg.1)]
  rw [one_mul]
  apply pow_le_pow_left₀ h1 _ 2
  apply le_trans _ ((le_div_iff₀ hv).mpr (show total a b c u*up A B u≤C by linarith only [hc.all]))
  unfold after total
  rw [←he]
  linarith only [mul_le_mul_of_nonneg_left hx hab]

lemma dark (H : Validity A B a b c C u) (hu : u∈Set.Icc (0:ℝ) 1)
    (hf : f∈Set.Icc (0:ℝ) 1) (hg : g∈Set.Icc (0:ℝ) 1) (he : u^2=f*g)
    (hv : 0<up A B u) (hq : q∈Set.Icc (0:ℝ) 1) (hD : 0≤D)
    (h1 : D≤a*q) (h2 : D≤b*q+(a-b)*((1-f)*(1-g)))
    (h3 : D≤c*q+(b-c)*(1-f*g)+(a-b)*((1-f)*(1-g))) :
    D^2≤q*(C/up A B u)^2 := by
  obtain ⟨hx,hy,hz⟩ := corners H hu hf hg he hv
  rcases le_total q ((1-f)*(1-g)) with h|h
  · exact chord (r:=a) (s:=0) hq.1 h (by simp) (by simpa using hx) hD (by simpa using h1)
  rcases le_total q (1-f*g) with h'|h'
  · apply chord (r:=b) (s:=(a-b)*((1-f)*(1-g))) h h' _ hy hD h2
    linarith only [hx]
  apply chord (r:=c) (s:=(b-c)*(1-f*g)+(a-b)*((1-f)*(1-g))) h' hq.2 _ _ hD
    (by linarith only [h3])
  · linarith only [hy]
  unfold after at hz
  linarith only [hz]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.PricePair
