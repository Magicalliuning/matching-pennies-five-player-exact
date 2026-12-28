import SoloPoly
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

structure Strip where
  k : ℕ
  lo : ℕ
  hi : ℕ
  bottom : ℕ
  top : ℕ
  hard : Bool

def Strip.start (s : Strip) : Tile := ⟨⟨0,1,1⟩,⟨s.bottom,s.top,25⟩⟩

def Strip.range (s : Strip) (L : ℝ) := (s.lo:ℝ)<100*L ∧ 100*L≤s.hi

def Tile.empty (B : Tile) (s : Strip) : Bool :=
  let a := B.ts.small
  let b := B.ts.great
  let c := B.us.small
  let d := B.us.great
  let P := B.ts.scale
  let Q := B.us.scale
  decide (b*Q≤c*P) ||
    (decide (b≤P) && decide (100*(b*Q+d*P)≤s.lo*P*Q+100*(b*d))) ||
    decide (s.hi*P*Q+100*(a*c)≤100*(a*Q+c*P))

def Tile.split (B : Tile) (coord side : Bool) : Tile :=
  let f := if side then Petal.Segment.R else Petal.Segment.L
  if coord then ⟨f B.ts,B.us⟩ else ⟨B.ts,f B.us⟩

variable {t u a b c d P Q l h : ℝ} {B : Tile} {s : Strip}

lemma bounds_empty (ht : t<1) (hu : u<1) (ho : u≤t) (hP : 0<P) (hQ : 0<Q)
    (h1 : a<P*t) (h2 : P*t≤b) (h3 : c<Q*u) (h4 : Q*u≤d)
    (h5 : l<100*rim t u) (h6 : 100*rim t u≤h) :
    ¬(b*Q≤c*P ∨ b≤P ∧ 100*(b*Q+d*P)≤l*P*Q+100*(b*d) ∨
        h*P*Q+100*(a*c)≤100*(a*Q+c*P)) := by
  have hp := mul_pos hP hQ
  unfold rim at h5 h6
  rintro (e|⟨hB,e⟩|e)
  · linarith only [e,mul_le_mul_of_nonneg_right h2 hQ.le,mul_lt_mul_of_pos_right h3 hP,
      mul_le_mul_of_nonneg_left ho hp.le]
  · linarith only [e,mul_lt_mul_of_pos_right h5 hp,
      mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg hQ.le (sub_nonneg.mpr hu.le)),
      mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hB)]
  · have ha := h1.trans (mul_lt_of_lt_one_right hP ht)
    linarith only [e,mul_le_mul_of_nonneg_right h6 hp.le,
      mul_pos (sub_pos.mpr h1) (mul_pos hQ (sub_pos.mpr hu)),
      mul_pos (sub_pos.mpr h3) (sub_pos.mpr ha)]

lemma not_empty (ht : t<1) (hu : u<1) (ho : u≤t) (hb : B.has t u)
    (hs : s.range (rim t u)) : B.empty s=false := by
  have hn := bounds_empty ht hu ho hb.1.1 hb.2.1 hb.1.2.1 hb.1.2.2 hb.2.2.1 hb.2.2.2 hs.1 hs.2
  by_contra! he
  have hh := Bool.eq_true_of_not_eq_false he
  simp only [Tile.empty,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  apply hn
  rcases hh with (h|⟨h1,h2⟩)|h
  · exact .inl (by exact_mod_cast h)
  · exact .inr (.inl ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩)
  · exact .inr (.inr (by exact_mod_cast h))

lemma half_tile (hb : B.has t u) (c : Bool) :
    (B.split c false).has t u ∨ (B.split c true).has t u := by
  cases c
  · exact (Petal.Segment.split hb.2).imp (fun h => ⟨hb.1,h⟩) (fun h => ⟨hb.1,h⟩)
  · exact (Petal.Segment.split hb.1).imp (fun h => ⟨h,hb.2⟩) (fun h => ⟨h,hb.2⟩)

def accepted (s : Strip) (B : Tile) := B.empty s || B.ready s.k s.hard

def certificate (s : Strip) : ℕ → Bool → Tile → Bool
  | 0, _, B => accepted s B
  | n+1, c, B => accepted s B || (certificate s n (!c) (B.split c false) &&
      certificate s n (!c) (B.split c true))

theorem covered {n : ℕ} {c : Bool} (ht : t<1) (hu : u<1) (ho : u≤t) (hb : B.has t u)
    (hs : s.range (rim t u)) (hc : certificate s n c B=true) :
    Figures s.k (rim t u) t u s.hard := by
  induction n generalizing c B with
  | zero =>
    rw [certificate,accepted,not_empty ht hu ho hb hs,Bool.false_or] at hc
    exact tile_check hb hc
  | succ n ih =>
    rw [certificate,accepted,not_empty ht hu ho hb hs,Bool.false_or,Bool.or_eq_true,
      Bool.and_eq_true] at hc
    rcases hc with hh|⟨hl,hr⟩
    · exact tile_check hb hh
    rcases half_tile hb c with hb|hb
    · exact ih hb hl
    · exact ih hb hr

def zone1 : Strip := ⟨5,8,75,0,12,true⟩
def zone2 : Strip := ⟨5,8,75,12,25,false⟩
def zone3 : Strip := ⟨4,75,92,0,10,true⟩
def zone4 : Strip := ⟨4,75,92,10,25,false⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
