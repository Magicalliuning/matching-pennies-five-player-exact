import QuarticBlock
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Quartic
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Wedge
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {r : Triangle} {G : Team} {s : Split}

def carries (t : Tab) (p : Bias) (G : Team) :=
  ∃ i j, G={i,j} ∧ i≠j ∧ 1/8≤strength p t i j

def mass1 (t : Tab) (p : Bias) (G : Team) :=
  8*(avg p (block t p true G)*avg p (block t p false G))

lemma mass_nn (t : Tab) (p : Bias) (G : Team) : 0≤mass1 t p G :=
  mul_nonneg (by norm_num) (mul_nonneg
    (avg_nonneg (fun z => (block_range _ _ _ _ z).1) p)
    (avg_nonneg (fun z => (block_range _ _ _ _ z).1) p))

lemma loss_pos (t : Tab) (p : Bias) (G : Team) : 0≤loss t p G :=
  mul_nonneg (mf_nonneg _ _ _ _) (mf_nonneg _ _ _ _)

lemma split_bound (t : Tab) (p : Bias) (s : Split)
    (hs : 256*loss t p s.second≤1) (ht : 256*loss t p s.third≤1) :
    productScore p t ^4 ≤ mass1 t p s.first^2*(64*lossSq t p s.first) := by
  have h1 := split_fourth t p s true
  have h2 := split_fourth t p s false
  have hh := mul_le_mul h1 h2 (pow_nonneg (win_nonneg _ _ _) _)
    ((pow_nonneg (win_nonneg _ _ _) _).trans h1)
  have hm : 256*loss t p s.second*(256*loss t p s.third)≤1 :=
    mul_le_one₀ hs (mul_nonneg (by norm_num) (loss_pos _ _ _)) ht
  have hd := mul_le_of_le_one_right
    (mul_nonneg (sq_nonneg (mass1 t p s.first)) (mul_nonneg (by norm_num : (0:ℝ)≤64)
      (loss_nn t p s.first))) hm
  change (128*(winMass t true p*winMass t false p))^4 ≤ _
  unfold mass1 lossSq loss at hd
  unfold mass1 lossSq
  linarith only [hh,hd]

lemma external (ht : Admissible t) (hd : Disjoint r.team G)
    (he : carries t p G)
    (hv : (161/200)*(64*lossSq t p r.team)<productScore p t^2) :
    256*loss t p G≤1 := by
  obtain ⟨i,j,rfl,hij,hl⟩ := he
  apply control ht hij hl
  by_contra! hn
  have hh := two_groups t p hd
  rw [r.team_card,show ({i,j} : Team).card=2 by simp [hij],
    show (4:ℝ)^2=16 by norm_num,show (4:ℝ)^3=64 by norm_num] at hh
  linarith only [hh,hv,mul_le_mul_of_nonneg_left hn (loss_nn t p r.team)]

theorem alternative (ht : Admissible t) (hr : s.first=r.team)
    (hs : carries t p s.second) (hu : carries t p s.third) :
    productScore p t ^2 ≤ (161/200)*(64*lossSq t p r.team) ∨
    productScore p t ^4 ≤ mass1 t p r.team^2*(64*lossSq t p r.team) := by
  rcases le_or_gt (productScore p t ^2) ((161/200)*(64*lossSq t p r.team)) with h|h
  · exact .inl h
  have h2 := external ht (hr ▸ s.fg) hs h
  have h3 := external ht (hr ▸ s.fl) hu h
  right
  rw [←hr]
  exact split_bound t p s h2 h3

lemma triple_price (ht : Admissible t) (ha : Lead p t r.i r.j)
    (hb : Lead p t r.j r.k ∨ Lead p t r.k r.j) :
    64*lossSq t p r.team≤301/500 := by
  by_contra! hn
  have B : Breaks t p r := ⟨ha,hb,hn⟩
  exact hb.elim (path_break ht B) (fork_break ht B)

theorem structured (ht : Admissible t) (hr : Core p t s.first)
    (h2 : carries t p s.second) (h3 : carries t p s.third) :
    productScore p t ^2 ≤ (161/200)*(301/500) := by
  obtain ⟨r,hf,h1,h⟩ := hr
  have hd := triple_price ht h1 h
  rcases alternative ht hf h2 h3 with hh|hh
  · exact hh.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have ha : mass1 t p r.team≤31/50 := r.first_cap ht p
  have he := mul_le_mul (pow_le_pow_left₀ (mass_nn _ _ _) ha 2) hd
    (mul_nonneg (by norm_num) (loss_nn _ _ _)) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [hh,he]

theorem two_duos (ht : Admissible t) (hp : TwoDuo p t) : productScore p t<697/1000 := by
  obtain ⟨s,hr,⟨i,j,hf,hi⟩,⟨k,l,hg,hk⟩⟩ := hp
  have ha : carries t p s.second := ⟨i,j,hf,hi.1.1,(hi.1.level ht).le⟩
  have hb : carries t p s.third := ⟨k,l,hg,hk.1.1,(hk.1.level ht).le⟩
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) ((structured ht hr ha hb).trans_lt (by norm_num))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Quartic
