import EightEdgeWitData
import EightEdgeCerts
import EightAssemble
import EightOrbit4

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

theorem g4_floorPay_le {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)} (hG : IsGraph7 p S adjG4)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  let e : Fin 8 → Die 7 := ![mkPair7 0 1 (by decide), mkPair7 0 5 (by decide), mkPair7 0 6 (by decide),
    mkPair7 1 4 (by decide), mkPair7 1 6 (by decide), mkPair7 2 3 (by decide), mkPair7 2 5 (by decide), mkPair7 3 4 (by decide)]
  have he_inj : Function.Injective e := by
    change ∀ ⦃i j : Fin 8⦄, e i = e j → i = j
    dsimp only [e]
    decide
  have hc : ∀ i : Fin 7, ∃ j : Fin 8, i∈(e j).val := by
    dsimp only [e]
    decide
  have hcovE : BinaryReduction.Sparse.Covers (Finset.univ.image e) := by
    intro i
    obtain ⟨j,hj⟩ := hc i
    exact ⟨e j,Finset.mem_image_of_mem _ (Finset.mem_univ j),hj⟩
  have hcov : ∀ i j : Fin 7, adjG4 i j → ∃ r : Fin 8,
      (e r).val = {i,j} ∨ (e r).val = {j,i} := by
    unfold adjG4
    dsimp only [e]
    decide
  obtain ⟨p8, hp8, g, hg_mono, hseen, hfp⟩ :=
    graph7_to_eval8 p t adjG4 hG e he_inj hcovE hcov a
  refine hfp.trans ?_
  have hcore (p' : Fin 8 → ℝ) (hp' : ∀ j, p' j ∈ Set.Icc (0 : ℝ) 1) (g' : Fin 7 → (Fin 8 → Bool) → Bool)
      (hg'm : ∀ i z z', (∀ j, z j = true → z' j = true) → g' i z = true → g' i z' = true)
      (hs' : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g' i z = g' i z')
      (hv2_and : ∀ u, (lift2_8 5 6 8).testBit (bits8 u) = g' 2 u) (a' : I) :
      min ((a' : ℝ) ^ k * eval8 p' (fun z => g' 0 z && g' 1 z && g' 2 z && g' 3 z && g' 4 z && g' 5 z && g' 6 z))
          ((1 - (a' : ℝ)) ^ k * eval8 p' (fun z => (!g' 0 z) && (!g' 1 z) && (!g' 2 z) && (!g' 3 z) && (!g' 4 z) && (!g' 5 z) && (!g' 6 z))) ≤ w := by
    rcases ess3_or_peel ho hn h7k p' hp' e he_inj g' hg'm hs' 0 1 5 6 (by decide) (by decide) (by decide)
      0 1 2 (by decide) (by decide) (by decide) (by simp [e, mkPair7]) (by simp [e, mkPair7]) (by simp [e, mkPair7])
      (fun j hj => by fin_cases j <;> simp [e, mkPair7] at hj ⊢) a' hw with ⟨m0, hm0, hg0⟩ | hle; swap; exact hle
    rcases ess3_or_peel ho hn h7k p' hp' e he_inj g' hg'm hs' 1 0 4 6 (by decide) (by decide) (by decide)
      0 3 4 (by decide) (by decide) (by decide) (by simp [e, mkPair7, Finset.pair_comm]) (by simp [e, mkPair7]) (by simp [e, mkPair7])
      (fun j hj => by fin_cases j <;> simp [e, mkPair7] at hj ⊢) a' hw with ⟨m1, hm1, hg1⟩ | hle; swap; exact hle
    rcases ess2_or_peel ho hn h7k p' hp' e he_inj g' hg'm hs' 3 2 4 (by decide) (by decide) 5 7 (by decide)
      (by simp [e, mkPair7, Finset.pair_comm]) (by simp [e, mkPair7]) (fun j hj => by fin_cases j <;> simp [e, mkPair7] at hj ⊢) a' hw with ⟨m3, hm3, hg3⟩ | hle; swap; exact hle
    rcases ess2_or_peel ho hn h7k p' hp' e he_inj g' hg'm hs' 4 1 3 (by decide) (by decide) 3 7 (by decide)
      (by simp [e, mkPair7, Finset.pair_comm]) (by simp [e, mkPair7, Finset.pair_comm]) (fun j hj => by fin_cases j <;> simp [e, mkPair7] at hj ⊢) a' hw with ⟨m4, hm4, hg4⟩ | hle; swap; exact hle
    rcases ess2_or_peel ho hn h7k p' hp' e he_inj g' hg'm hs' 5 0 2 (by decide) (by decide) 1 6 (by decide)
      (by simp [e, mkPair7, Finset.pair_comm]) (by simp [e, mkPair7, Finset.pair_comm]) (fun j hj => by fin_cases j <;> simp [e, mkPair7] at hj ⊢) a' hw with ⟨m5, hm5, hg5⟩ | hle; swap; exact hle
    rcases ess2_or_peel ho hn h7k p' hp' e he_inj g' hg'm hs' 6 0 1 (by decide) (by decide) 2 4 (by decide)
      (by simp [e, mkPair7, Finset.pair_comm]) (by simp [e, mkPair7, Finset.pair_comm]) (fun j hj => by fin_cases j <;> simp [e, mkPair7] at hj ⊢) a' hw with ⟨m6, hm6, hg6⟩ | hle; swap; exact hle
    let v0 := lift3_8 0 1 2 m0; let v1 := lift3_8 0 3 4 m1; let v3 := lift2_8 5 7 m3
    let v4 := lift2_8 3 7 m4; let v5 := lift2_8 1 6 m5; let v6 := lift2_8 2 4 m6
    have hv0_mem : v0 ∈ g4V0 := by rw [g4V0_eq]; exact List.mem_map_of_mem (include3 hm0)
    have hv1_mem : v1 ∈ g4V1 := by rw [g4V1_eq]; exact List.mem_map_of_mem (include3 hm1)
    have hv3_mem : v3 ∈ g4V3 := by rw [g4V3_eq]; exact List.mem_map_of_mem hm3
    have hv4_mem : v4 ∈ g4V4 := by rw [g4V4_eq]; exact List.mem_map_of_mem hm4
    have hv5_mem : v5 ∈ g4V5 := by rw [g4V5_eq]; exact List.mem_map_of_mem hm5
    have hv6_mem : v6 ∈ g4V6 := by rw [g4V6_eq]; exact List.mem_map_of_mem hm6
    rw [← g4Slices_fst] at hv0_mem
    obtain ⟨⟨v0', wits⟩, hmem_sl, hv0_eq⟩ := List.mem_map.mp hv0_mem; dsimp only at hv0_eq
    have hsl_ok : checkG4Slice v0 wits = true := by rw [← hv0_eq]; exact List.all_eq_true.mp checkAllG4_ok (v0', wits) hmem_sl
    obtain ⟨wit, hwit_lt, hchk⟩ := checkSlice5_extract hsl_ok hv1_mem hv3_mem hv4_mem hv5_mem hv6_mem
    have hleA := foldl_or_le_ALL256
    have hv0_le : v0 ≤ ALL256 := hleA _; have hv1_le : v1 ≤ ALL256 := hleA _
    have hv2_le : g4V2 ≤ ALL256 := by rw [g4V2_eq]; exact hleA _
    have hv3_le : v3 ≤ ALL256 := hleA _; have hv4_le : v4 ≤ ALL256 := hleA _
    have hv5_le : v5 ≤ ALL256 := hleA _; have hv6_le : v6 ≤ ALL256 := hleA _
    have zz0 (u : Fin 8 → Bool) : v0.testBit (bits8 u)=g' 0 u := hg0 u
    have zz1 (u : Fin 8 → Bool) : v1.testBit (bits8 u)=g' 1 u := hg1 u
    have zz2 (u : Fin 8 → Bool) : g4V2.testBit (bits8 u)=g' 2 u := by rw [g4V2_eq]; exact hv2_and u
    have zz3 (u : Fin 8 → Bool) : v3.testBit (bits8 u)=g' 3 u := hg3 u
    have zz4 (u : Fin 8 → Bool) : v4.testBit (bits8 u)=g' 4 u := hg4 u
    have zz5 (u : Fin 8 → Bool) : v5.testBit (bits8 u)=g' 5 u := hg5 u
    have zz6 (u : Fin 8 → Bool) : v6.testBit (bits8 u)=g' 6 u := hg6 u
    refine finish_eval8_slice ho hn h7k p' hp' e he_inj g' hg'm hs' g4OrbsRaw g4PbTree 2 2 (by decide) (by decide)
      autG4Perm autG4Equiv (fun _ _ => rfl) g4OrbsRaw_sound g4PbTree_valid _ _ wit hwit_lt hchk ?_ ?_ a' hw
    · intro u; simp only [Nat.testBit_and, zz0 u, zz1 u, zz2 u, zz3 u, zz4 u, zz5 u, zz6 u]; ac_rfl
    · intro u; have hlt := testBit_bits8_lt u
      simp only [Nat.testBit_and, testBit_sub_ALL256 _ hv0_le _ hlt, testBit_sub_ALL256 _ hv1_le _ hlt,
        testBit_sub_ALL256 _ hv2_le _ hlt, testBit_sub_ALL256 _ hv3_le _ hlt, testBit_sub_ALL256 _ hv4_le _ hlt,
        testBit_sub_ALL256 _ hv5_le _ hlt, testBit_sub_ALL256 _ hv6_le _ hlt]
      simp only [zz0 u, zz1 u, zz2 u, zz3 u, zz4 u, zz5 u, zz6 u]; ac_rfl
  rcases ess2_or_peel ho hn h7k p8 hp8 e he_inj g hg_mono hseen 2 3 5 (by decide) (by decide) 5 6 (by decide)
    (by simp [e, mkPair7]) (by simp [e, mkPair7]) (fun j hj => by fin_cases j <;> simp [e, mkPair7] at hj ⊢) a hw with ⟨m2, hm2, hg2⟩ | hle; swap; exact hle
  have hm2_cases : m2 = 8 ∨ m2 = 14 := by simpa [SevenEdgeWitData.f2List] using hm2
  rcases hm2_cases with rfl | rfl
  · exact hcore p8 hp8 g hg_mono hseen hg2 a
  · rw [eval8_complement_sym p8 g a k]
    apply hcore (fun j => 1 - p8 j)
      (fun j => ⟨sub_nonneg.mpr (hp8 j).2, sub_le_self _ (hp8 j).1⟩)
      (fun i z => !(g i (fun j => !(z j)))) ?_ ?_
      (lift2_or_complement 5 6 (g 2) hg2) (⟨1 - (a:ℝ),sub_nonneg.mpr a.property.2,sub_le_self _ a.property.1⟩ : I)
    · intro i z z' hle h
      simp only [Bool.not_eq_true'] at h ⊢
      have up : ∀ j, (!(z' j)) = true → (!(z j)) = true := by
        intro j hj
        have hl := hle j
        cases h0 : z j <;> cases h1 : z' j <;> simp [h0,h1] at hl hj ⊢
      cases hx : g i (fun j => !(z' j))
      · rfl
      have hbad := hg_mono i _ _ up hx
      rw [h] at hbad
      contradiction
    intro i z z' h
    exact congrArg Bool.not (hseen i _ _ fun j hj => congrArg Bool.not (h j hj))

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
