import NineCharts00
import NineCharts01
import NineCharts02
import NineCharts03
import NineCharts04
import NineCharts05
import NineCharts06
import NineCharts07
import NineCharts08
import NineCharts09
import NineCharts10
import NineCharts11

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineMoves : List Chart := (((nineCharts00 ++ (nineCharts01 ++ nineCharts02)) ++ (nineCharts03 ++ (nineCharts04 ++ nineCharts05))) ++ ((nineCharts06 ++ (nineCharts07 ++ nineCharts08)) ++ (nineCharts09 ++ (nineCharts10 ++ nineCharts11))))

def nineActions : ℕ → Chart := chartsFrom nineDefault nineMoves

theorem nineActions_ok : Charts nine nineActions :=
  charts_ok (charts_piece (charts_piece (charts_piece nineCharts00_ok (charts_piece nineCharts01_ok nineCharts02_ok)) (charts_piece nineCharts03_ok (charts_piece nineCharts04_ok nineCharts05_ok))) (charts_piece (charts_piece nineCharts06_ok (charts_piece nineCharts07_ok nineCharts08_ok)) (charts_piece nineCharts09_ok (charts_piece nineCharts10_ok nineCharts11_ok)))) nineDefault_ok

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
