import SoloFinish
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem certified1 : certificate zone1 10 true zone1.start=true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem certified2 : certificate zone2 9 true zone2.start=true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem certified3 : certificate zone3 9 true zone3.start=true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem certified4 : certificate zone4 6 true zone4.start=true := by decide +kernel

theorem choose {t u : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (ho : u≤t) (hl : rim t u ∈ Set.Ioc (2/25:ℝ) (23/25)) :
    ∃ k h, Choice k (rim t u) t u h := by
  have hh : rim t u ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith [hl.1],hl.2.trans (by norm_num)⟩
  rcases le_or_gt (rim t u) (3/4) with h1|h1
  · rcases le_or_gt u (12/25) with h2|h2
    · refine ⟨5,true,⟨by norm_num,hh,hu,ht,ho,rfl,fun _ => by linarith only [h2],?_⟩⟩
      have he := covered ht.2 hu.2 ho (s:=zone1) (B:=zone1.start)
        (by norm_num [Tile.has,Strip.start,zone1,Petal.Segment.inside];constructor
            · exact ⟨ht.1,ht.2.le⟩
            · exact ⟨by linarith [hu.1],by linarith⟩)
        (by norm_num [zone1,Strip.range];exact ⟨by linarith [hl.1],by linarith⟩) certified1
      simpa only [zone1,Nat.cast_ofNat] using he
    refine ⟨5,false,⟨by norm_num,hh,hu,ht,ho,rfl,by simp,?_⟩⟩
    have he := covered ht.2 hu.2 ho (s:=zone2) (B:=zone2.start)
      (by norm_num [Tile.has,Strip.start,zone2,Petal.Segment.inside];constructor
          · exact ⟨ht.1,ht.2.le⟩
          · exact ⟨by linarith,by linarith [hu.2]⟩)
      (by norm_num [zone2,Strip.range];exact ⟨by linarith [hl.1],by linarith⟩) certified2
    simpa only [zone2,Nat.cast_ofNat] using he
  rcases le_or_gt u (2/5) with h2|h2
  · refine ⟨4,true,⟨by norm_num,hh,hu,ht,ho,rfl,fun _ => by linarith only [h2],?_⟩⟩
    have he := covered ht.2 hu.2 ho (s:=zone3) (B:=zone3.start)
      (by norm_num [Tile.has,Strip.start,zone3,Petal.Segment.inside];constructor
          · exact ⟨ht.1,ht.2.le⟩
          · exact ⟨by linarith [hu.1],by linarith⟩)
      (by norm_num [zone3,Strip.range];exact ⟨by linarith,by linarith [hl.2]⟩) certified3
    simpa only [zone3,Nat.cast_ofNat] using he
  refine ⟨4,false,⟨by norm_num,hh,hu,ht,ho,rfl,by simp,?_⟩⟩
  have he := covered ht.2 hu.2 ho (s:=zone4) (B:=zone4.start)
    (by norm_num [Tile.has,Strip.start,zone4,Petal.Segment.inside];constructor
        · exact ⟨ht.1,ht.2.le⟩
        · exact ⟨by linarith,by linarith [hu.2]⟩)
    (by norm_num [zone4,Strip.range];exact ⟨by linarith,by linarith [hl.2]⟩) certified4
  simpa only [zone4,Nat.cast_ofNat] using he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
