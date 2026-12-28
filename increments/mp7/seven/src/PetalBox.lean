import PackTensor
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

open Pack
structure Segment where
  small : ℕ
  great : ℕ
  scale : ℕ

def Segment.L (R : Segment) : Segment := ⟨2*R.small,R.small+R.great,2*R.scale⟩
def Segment.R (R : Segment) : Segment := ⟨R.small+R.great,2*R.great,2*R.scale⟩
def Segment.inside (R : Segment) (x : ℝ) : Prop :=
  0 < (R.scale:ℝ) ∧ (R.small:ℝ)<R.scale*x ∧ R.scale*x ≤ (R.great:ℝ)

lemma Segment.split {r : Segment} {x : ℝ} (h : r.inside x) :
    r.L.inside x ∨ r.R.inside x := by
  obtain ⟨h1,h2,h3⟩ := h
  simp only [inside,L,R,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rcases le_or_gt (2*(r.scale:ℝ)*x) ((r.small:ℝ)+r.great) with h|h
  · exact .inl ⟨by linarith,by linarith,h⟩
  · exact .inr ⟨by linarith,h,by linarith⟩

open Pack.Poly in
def Segment.num (r : Segment) (w : Poly) := const r.great+const r.small*w
open Pack.Poly in
def Segment.den (r : Segment) (w : Poly) := const r.scale*(1+w)

lemma Segment.point {r : Segment} {x : ℝ} (h : r.inside x) :
    ∃ v : ℝ, 0≤v ∧ 0<(r.scale:ℝ)*(1+v) ∧
      (r.great:ℝ)+r.small*v=(r.scale:ℝ)*(1+v)*x := by
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨v,hv,he⟩ := Wide.reverse_scale h2 h3
  exact ⟨v,hv,by positivity,by
    have hh := (eq_div_iff (by positivity : (1:ℝ)+v≠0)).mp he
    linarith only [hh]⟩

structure Box where
  r : Segment
  s : Segment
  x : Segment
  z : Segment
def Box.has (B : Box) (s h x z : ℝ) : Prop :=
  B.r.inside h ∧ B.s.inside s ∧ B.x.inside x ∧ B.z.inside (1-z)

inductive Coord where
  | prob
  | arm
  | mass
  | gap

def Box.half (B : Box) (c : Coord) (part : Bool) : Box :=
  let f := if part then Segment.R else Segment.L
  match c with
  | .prob => {B with r := f B.r}
  | .arm => {B with s := f B.s}
  | .mass => {B with x := f B.x}
  | .gap => {B with z := f B.z}

lemma Box.cases {B : Box} {s h x z : ℝ} (hb : B.has s h x z) (c : Coord) :
    (B.half c false).has s h x z ∨ (B.half c true).has s h x z := by
  obtain ⟨h1,h2,h3,h4⟩ := hb
  cases c
  · exact (Segment.split (r:=B.r) h1).imp (fun h => ⟨h,h2,h3,h4⟩) (fun h => ⟨h,h2,h3,h4⟩)
  · exact (Segment.split (r:=B.s) h2).imp (fun h => ⟨h1,h,h3,h4⟩) (fun h => ⟨h1,h,h3,h4⟩)
  · exact (Segment.split (r:=B.x) h3).imp (fun h => ⟨h1,h2,h,h4⟩) (fun h => ⟨h1,h2,h,h4⟩)
  · exact (Segment.split (r:=B.z) h4).imp (fun h => ⟨h1,h2,h3,h⟩) (fun h => ⟨h1,h2,h3,h⟩)

def root : Box := ⟨⟨0,1,1⟩,⟨2,3,3⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩

lemma root_has {s h x z : ℝ} (hs : s ∈ Set.Ioc (2/3:ℝ) 1) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1) : root.has s h x z := by
  norm_num [root,Box.has,Segment.inside]
  exact ⟨⟨hh.1,hh.2⟩,⟨by linarith [hs.1],by linarith [hs.2]⟩,⟨hx.1,hx.2⟩,
    by linarith [hz.2],by linarith [hz.1]⟩

structure Band where
  lo : ℕ
  hi : ℕ
  tilt : ℕ

structure Cert where
  rate : ℕ
  cap : ℕ
  blend : ℕ
  tangent : ℕ

def grid : ℕ := 1000000
def precision : ℝ := (grid:ℝ)
lemma precision_pos : 0 < precision := by norm_num [precision,grid]

def Band.a (b : Band) : ℝ := b.lo/precision
def Band.d (b : Band) : ℝ := b.hi/precision
def Band.c (b : Band) : ℝ := b.tilt/precision

def Cert.A (p : Cert) : ℝ := p.rate/precision
def Cert.B (p : Cert) : ℝ := p.cap/precision
def Cert.T (p : Cert) : ℝ := p.blend/precision
def Cert.H (p : Cert) : ℝ := p.tangent/precision

def Cert.valid (p : Cert) := decide (p.blend ≤ grid) && decide (0<p.tangent)
lemma Cert.props {p : Cert} (hp : p.valid=true) :
    0≤p.A ∧ 0≤p.B ∧ p.T ∈ Set.Icc (0:ℝ) 1 ∧ 0<p.H := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hp
  refine ⟨div_nonneg (Nat.cast_nonneg _) precision_pos.le,
    div_nonneg (Nat.cast_nonneg _) precision_pos.le,
    ⟨div_nonneg (Nat.cast_nonneg _) precision_pos.le,(div_le_one precision_pos).mpr ?_⟩,
    div_pos (by exact_mod_cast hp.2) precision_pos⟩
  unfold precision
  exact_mod_cast hp.1

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
