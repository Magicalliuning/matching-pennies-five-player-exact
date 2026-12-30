import MaskBuckets

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks

set_option exponentiation.threshold 1100
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def nineBranch017 : List Test := [
  ⟨⟨(248,248),(248,248),(57472,57472),(57472,57472),(65262,65262)⟩,0,3,(.merge 1 4 (.wire 3 65 66 420 420) (.wire 4 4 17 65 336) (.wire 1 1 112 336 420) (.wire 32 32 3 65 322) (.wire 1 1 70 322 420))⟩,
  ⟨⟨(168,248),(248,248),(41088,41088),(57472,57472),(65262,65262)⟩,0,3,(.merge 1 4 (.wire 3 65 66 420 420) (.wire 4 4 17 65 336) (.wire 1 1 112 336 420) (.wire 32 32 3 65 322) (.wire 1 1 70 322 420))⟩,
  ⟨⟨(200,248),(168,248),(49280,49280),(41088,41088),(65262,65262)⟩,0,3,(.merge 1 4 (.wire 3 65 66 420 420) (.wire 0 0 0 0 0) (.wire 1 1 112 336 420) (.wire 32 32 3 65 322) (.wire 1 1 66 66 420))⟩,
  ⟨⟨(234,234),(232,232),(57344,60074),(57472,57472),(57472,57472)⟩,6,8,(.merge 0 1 (.wire 1 1 56 216 228) (.wire 6 6 56 200 240) (.wire 0 0 0 0 0) (.wire 1 1 80 56 228) (.wire 64 64 5 5 56))⟩,
  ⟨⟨(168,168),(168,168),(32768,32768),(57472,57472),(57472,57472)⟩,1,4,(.merge 2 5 (.wire 3 12 66 132 201) (.wire 3 40 66 416 201) (.wire 1 1 10 10 416) (.wire 5 10 66 388 201) (.wire 8 8 3 3 388))⟩,
  ⟨⟨(168,168),(168,168),(32768,32768),(57472,57472),(57504,57504)⟩,1,4,(.merge 2 5 (.wire 3 12 66 132 201) (.wire 3 40 66 416 201) (.wire 1 1 128 128 10) (.wire 5 10 66 132 201) (.wire 8 8 3 3 388))⟩,
  ⟨⟨(168,168),(168,168),(32768,32768),(57504,57504),(57504,57504)⟩,1,4,(.merge 2 5 (.wire 3 12 66 132 201) (.wire 3 40 66 416 201) (.wire 1 1 128 128 10) (.wire 5 10 66 132 201) (.wire 8 8 3 3 388))⟩,
  ⟨⟨(168,168),(168,168),(32768,32768),(57504,57504),(57536,57536)⟩,1,2,(.merge 4 5 (.wire 3 24 66 144 201) (.wire 3 40 66 160 201) (.wire 8 8 3 3 480) (.wire 3 24 336 386 201) (.wire 8 8 128 128 3))⟩,
  ⟨⟨(168,168),(168,168),(32768,32768),(57344,57344),(57344,57344)⟩,1,2,(.merge 4 5 (.wire 3 24 322 400 201) (.wire 3 40 322 416 201) (.wire 8 8 3 3 320) (.wire 3 24 336 386 201) (.wire 8 8 3 3 384))⟩]

def nineBranch017Rows : List Tuple := nineBranch017.map Test.r

theorem nineBranch017_ok : Good nine nineBranch017Rows :=
  direct (accept (A:=nineBranch017) (by decide))

theorem nineBranch017_count : nineBranch017Rows.length=9 := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
