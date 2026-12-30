import NineFirst
import NineGroup000
import NineGroup001
import NineGroup002
import NineGroup003
import NineGroup004
import NineGroup005
import NineGroup006
import NineGroup007
import NineGroup008
import NineGroup009
import NineGroup010
import NineGroup011
import NineGroup012
import NineGroup013
import NineGroup014
import NineGroup015
import NineGroup016
import NineGroup017
import NineGroup018
import NineGroup019
import NineGroup020
import NineGroup021
import NineGroup022
import NineGroup023
import NineGroup024
import NineGroup025
import NineGroup026
import NineGroup027
import NineGroup028
import NineGroup029
import NineGroup030
import NineGroup031
import NineGroup032
import NineGroup033
import NineGroup034
import NineGroup035
import NineGroup036
import NineGroup037
import NineGroup038
import NineGroup039
import NineGroup040
import NineGroup041
import NineGroup042
import NineGroup043
import NineGroup044
import NineGroup045
import NineGroup046
import NineGroup047
import NineGroup048
import NineGroup049
import NineGroup050
import NineGroup051
import NineGroup052
import NineGroup053
import NineGroup054
import NineGroup055
import NineGroup056
import NineGroup057
import NineGroup058
import NineGroup059
import NineGroup060
import NineGroup061
import NineGroup062
import NineGroup063
import NineGroup064
import NineGroup065
import NineGroup066
import NineGroup067
import NineGroup068
import NineGroup069
import NineGroup070
import NineGroup071
import NineGroup072
import NineGroup073
import NineGroup074
import NineGroup075
import NineGroup076
import NineGroup077
import NineGroup078
import NineGroup079
import NineGroup080
import NineGroup081
import NineGroup082
import NineGroup083
import NineGroup084
import NineGroup085
import NineGroup086
import NineGroup087
import NineGroup088
import NineBranch000
import NineBranch001
import NineBranch002
import NineBranch003
import NineBranch004
import NineBranch005
import NineBranch006
import NineBranch007
import NineBranch008
import NineBranch009
import NineBranch010
import NineBranch011
import NineBranch012
import NineBranch013
import NineBranch014
import NineBranch015
import NineBranch016
import NineBranch017

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks

set_option exponentiation.threshold 1100
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def nineFirstRows : List Tuple := nineFirst.map Test.r
theorem nineFirst_good : Good nine nineFirstRows := direct nineFirst_ok
theorem nineFirst_count : nineFirstRows.length=200 := by decide

def nineSetLLLLLR : List Tuple := nineGroup000Rows ++ nineGroup001Rows
theorem nineSetLLLLLR_ok : Good nine nineSetLLLLLR := link nineGroup000_ok nineGroup001_ok
theorem nineSetLLLLLR_count : nineSetLLLLLR.length=639 := by
  rw [nineSetLLLLLR,List.length_append,nineGroup000_count,nineGroup001_count]

def nineSetLLLLL : List Tuple := nineFirstRows ++ nineSetLLLLLR
theorem nineSetLLLLL_ok : Good nine nineSetLLLLL := link nineFirst_good nineSetLLLLLR_ok
theorem nineSetLLLLL_count : nineSetLLLLL.length=839 := by
  rw [nineSetLLLLL,List.length_append,nineFirst_count,nineSetLLLLLR_count]

def nineSetLLLLRR : List Tuple := nineGroup003Rows ++ nineGroup004Rows
theorem nineSetLLLLRR_ok : Good nine nineSetLLLLRR := link nineGroup003_ok nineGroup004_ok
theorem nineSetLLLLRR_count : nineSetLLLLRR.length=574 := by
  rw [nineSetLLLLRR,List.length_append,nineGroup003_count,nineGroup004_count]

def nineSetLLLLR : List Tuple := nineGroup002Rows ++ nineSetLLLLRR
theorem nineSetLLLLR_ok : Good nine nineSetLLLLR := link nineGroup002_ok nineSetLLLLRR_ok
theorem nineSetLLLLR_count : nineSetLLLLR.length=879 := by
  rw [nineSetLLLLR,List.length_append,nineGroup002_count,nineSetLLLLRR_count]

def nineSetLLLL : List Tuple := nineSetLLLLL ++ nineSetLLLLR
theorem nineSetLLLL_ok : Good nine nineSetLLLL := link nineSetLLLLL_ok nineSetLLLLR_ok
theorem nineSetLLLL_count : nineSetLLLL.length=1718 := by
  rw [nineSetLLLL,List.length_append,nineSetLLLLL_count,nineSetLLLLR_count]

def nineSetLLLRLR : List Tuple := nineGroup006Rows ++ nineGroup007Rows
theorem nineSetLLLRLR_ok : Good nine nineSetLLLRLR := link nineGroup006_ok nineGroup007_ok
theorem nineSetLLLRLR_count : nineSetLLLRLR.length=598 := by
  rw [nineSetLLLRLR,List.length_append,nineGroup006_count,nineGroup007_count]

def nineSetLLLRL : List Tuple := nineGroup005Rows ++ nineSetLLLRLR
theorem nineSetLLLRL_ok : Good nine nineSetLLLRL := link nineGroup005_ok nineSetLLLRLR_ok
theorem nineSetLLLRL_count : nineSetLLLRL.length=863 := by
  rw [nineSetLLLRL,List.length_append,nineGroup005_count,nineSetLLLRLR_count]

def nineSetLLLRRL : List Tuple := nineGroup008Rows ++ nineGroup009Rows
theorem nineSetLLLRRL_ok : Good nine nineSetLLLRRL := link nineGroup008_ok nineGroup009_ok
theorem nineSetLLLRRL_count : nineSetLLLRRL.length=548 := by
  rw [nineSetLLLRRL,List.length_append,nineGroup008_count,nineGroup009_count]

def nineSetLLLRRR : List Tuple := nineGroup010Rows ++ nineGroup011Rows
theorem nineSetLLLRRR_ok : Good nine nineSetLLLRRR := link nineGroup010_ok nineGroup011_ok
theorem nineSetLLLRRR_count : nineSetLLLRRR.length=585 := by
  rw [nineSetLLLRRR,List.length_append,nineGroup010_count,nineGroup011_count]

def nineSetLLLRR : List Tuple := nineSetLLLRRL ++ nineSetLLLRRR
theorem nineSetLLLRR_ok : Good nine nineSetLLLRR := link nineSetLLLRRL_ok nineSetLLLRRR_ok
theorem nineSetLLLRR_count : nineSetLLLRR.length=1133 := by
  rw [nineSetLLLRR,List.length_append,nineSetLLLRRL_count,nineSetLLLRRR_count]

def nineSetLLLR : List Tuple := nineSetLLLRL ++ nineSetLLLRR
theorem nineSetLLLR_ok : Good nine nineSetLLLR := link nineSetLLLRL_ok nineSetLLLRR_ok
theorem nineSetLLLR_count : nineSetLLLR.length=1996 := by
  rw [nineSetLLLR,List.length_append,nineSetLLLRL_count,nineSetLLLRR_count]

def nineSetLLL : List Tuple := nineSetLLLL ++ nineSetLLLR
theorem nineSetLLL_ok : Good nine nineSetLLL := link nineSetLLLL_ok nineSetLLLR_ok
theorem nineSetLLL_count : nineSetLLL.length=3714 := by
  rw [nineSetLLL,List.length_append,nineSetLLLL_count,nineSetLLLR_count]

def nineSetLLRLLR : List Tuple := nineGroup013Rows ++ nineGroup014Rows
theorem nineSetLLRLLR_ok : Good nine nineSetLLRLLR := link nineGroup013_ok nineGroup014_ok
theorem nineSetLLRLLR_count : nineSetLLRLLR.length=556 := by
  rw [nineSetLLRLLR,List.length_append,nineGroup013_count,nineGroup014_count]

def nineSetLLRLL : List Tuple := nineGroup012Rows ++ nineSetLLRLLR
theorem nineSetLLRLL_ok : Good nine nineSetLLRLL := link nineGroup012_ok nineSetLLRLLR_ok
theorem nineSetLLRLL_count : nineSetLLRLL.length=867 := by
  rw [nineSetLLRLL,List.length_append,nineGroup012_count,nineSetLLRLLR_count]

def nineSetLLRLRL : List Tuple := nineGroup015Rows ++ nineGroup016Rows
theorem nineSetLLRLRL_ok : Good nine nineSetLLRLRL := link nineGroup015_ok nineGroup016_ok
theorem nineSetLLRLRL_count : nineSetLLRLRL.length=610 := by
  rw [nineSetLLRLRL,List.length_append,nineGroup015_count,nineGroup016_count]

def nineSetLLRLRR : List Tuple := nineGroup017Rows ++ nineGroup018Rows
theorem nineSetLLRLRR_ok : Good nine nineSetLLRLRR := link nineGroup017_ok nineGroup018_ok
theorem nineSetLLRLRR_count : nineSetLLRLRR.length=598 := by
  rw [nineSetLLRLRR,List.length_append,nineGroup017_count,nineGroup018_count]

def nineSetLLRLR : List Tuple := nineSetLLRLRL ++ nineSetLLRLRR
theorem nineSetLLRLR_ok : Good nine nineSetLLRLR := link nineSetLLRLRL_ok nineSetLLRLRR_ok
theorem nineSetLLRLR_count : nineSetLLRLR.length=1208 := by
  rw [nineSetLLRLR,List.length_append,nineSetLLRLRL_count,nineSetLLRLRR_count]

def nineSetLLRL : List Tuple := nineSetLLRLL ++ nineSetLLRLR
theorem nineSetLLRL_ok : Good nine nineSetLLRL := link nineSetLLRLL_ok nineSetLLRLR_ok
theorem nineSetLLRL_count : nineSetLLRL.length=2075 := by
  rw [nineSetLLRL,List.length_append,nineSetLLRLL_count,nineSetLLRLR_count]

def nineSetLLRRLR : List Tuple := nineGroup020Rows ++ nineGroup021Rows
theorem nineSetLLRRLR_ok : Good nine nineSetLLRRLR := link nineGroup020_ok nineGroup021_ok
theorem nineSetLLRRLR_count : nineSetLLRRLR.length=609 := by
  rw [nineSetLLRRLR,List.length_append,nineGroup020_count,nineGroup021_count]

def nineSetLLRRL : List Tuple := nineGroup019Rows ++ nineSetLLRRLR
theorem nineSetLLRRL_ok : Good nine nineSetLLRRL := link nineGroup019_ok nineSetLLRRLR_ok
theorem nineSetLLRRL_count : nineSetLLRRL.length=926 := by
  rw [nineSetLLRRL,List.length_append,nineGroup019_count,nineSetLLRRLR_count]

def nineSetLLRRRL : List Tuple := nineGroup022Rows ++ nineGroup023Rows
theorem nineSetLLRRRL_ok : Good nine nineSetLLRRRL := link nineGroup022_ok nineGroup023_ok
theorem nineSetLLRRRL_count : nineSetLLRRRL.length=584 := by
  rw [nineSetLLRRRL,List.length_append,nineGroup022_count,nineGroup023_count]

def nineSetLLRRRR : List Tuple := nineGroup024Rows ++ nineGroup025Rows
theorem nineSetLLRRRR_ok : Good nine nineSetLLRRRR := link nineGroup024_ok nineGroup025_ok
theorem nineSetLLRRRR_count : nineSetLLRRRR.length=608 := by
  rw [nineSetLLRRRR,List.length_append,nineGroup024_count,nineGroup025_count]

def nineSetLLRRR : List Tuple := nineSetLLRRRL ++ nineSetLLRRRR
theorem nineSetLLRRR_ok : Good nine nineSetLLRRR := link nineSetLLRRRL_ok nineSetLLRRRR_ok
theorem nineSetLLRRR_count : nineSetLLRRR.length=1192 := by
  rw [nineSetLLRRR,List.length_append,nineSetLLRRRL_count,nineSetLLRRRR_count]

def nineSetLLRR : List Tuple := nineSetLLRRL ++ nineSetLLRRR
theorem nineSetLLRR_ok : Good nine nineSetLLRR := link nineSetLLRRL_ok nineSetLLRRR_ok
theorem nineSetLLRR_count : nineSetLLRR.length=2118 := by
  rw [nineSetLLRR,List.length_append,nineSetLLRRL_count,nineSetLLRRR_count]

def nineSetLLR : List Tuple := nineSetLLRL ++ nineSetLLRR
theorem nineSetLLR_ok : Good nine nineSetLLR := link nineSetLLRL_ok nineSetLLRR_ok
theorem nineSetLLR_count : nineSetLLR.length=4193 := by
  rw [nineSetLLR,List.length_append,nineSetLLRL_count,nineSetLLRR_count]

def nineSetLL : List Tuple := nineSetLLL ++ nineSetLLR
theorem nineSetLL_ok : Good nine nineSetLL := link nineSetLLL_ok nineSetLLR_ok
theorem nineSetLL_count : nineSetLL.length=7907 := by
  rw [nineSetLL,List.length_append,nineSetLLL_count,nineSetLLR_count]

def nineSetLRLLLR : List Tuple := nineGroup027Rows ++ nineGroup028Rows
theorem nineSetLRLLLR_ok : Good nine nineSetLRLLLR := link nineGroup027_ok nineGroup028_ok
theorem nineSetLRLLLR_count : nineSetLRLLLR.length=524 := by
  rw [nineSetLRLLLR,List.length_append,nineGroup027_count,nineGroup028_count]

def nineSetLRLLL : List Tuple := nineGroup026Rows ++ nineSetLRLLLR
theorem nineSetLRLLL_ok : Good nine nineSetLRLLL := link nineGroup026_ok nineSetLRLLLR_ok
theorem nineSetLRLLL_count : nineSetLRLLL.length=852 := by
  rw [nineSetLRLLL,List.length_append,nineGroup026_count,nineSetLRLLLR_count]

def nineSetLRLLRR : List Tuple := nineGroup030Rows ++ nineGroup031Rows
theorem nineSetLRLLRR_ok : Good nine nineSetLRLLRR := link nineGroup030_ok nineGroup031_ok
theorem nineSetLRLLRR_count : nineSetLRLLRR.length=633 := by
  rw [nineSetLRLLRR,List.length_append,nineGroup030_count,nineGroup031_count]

def nineSetLRLLR : List Tuple := nineGroup029Rows ++ nineSetLRLLRR
theorem nineSetLRLLR_ok : Good nine nineSetLRLLR := link nineGroup029_ok nineSetLRLLRR_ok
theorem nineSetLRLLR_count : nineSetLRLLR.length=961 := by
  rw [nineSetLRLLR,List.length_append,nineGroup029_count,nineSetLRLLRR_count]

def nineSetLRLL : List Tuple := nineSetLRLLL ++ nineSetLRLLR
theorem nineSetLRLL_ok : Good nine nineSetLRLL := link nineSetLRLLL_ok nineSetLRLLR_ok
theorem nineSetLRLL_count : nineSetLRLL.length=1813 := by
  rw [nineSetLRLL,List.length_append,nineSetLRLLL_count,nineSetLRLLR_count]

def nineSetLRLRLR : List Tuple := nineGroup033Rows ++ nineGroup034Rows
theorem nineSetLRLRLR_ok : Good nine nineSetLRLRLR := link nineGroup033_ok nineGroup034_ok
theorem nineSetLRLRLR_count : nineSetLRLRLR.length=624 := by
  rw [nineSetLRLRLR,List.length_append,nineGroup033_count,nineGroup034_count]

def nineSetLRLRL : List Tuple := nineGroup032Rows ++ nineSetLRLRLR
theorem nineSetLRLRL_ok : Good nine nineSetLRLRL := link nineGroup032_ok nineSetLRLRLR_ok
theorem nineSetLRLRL_count : nineSetLRLRL.length=841 := by
  rw [nineSetLRLRL,List.length_append,nineGroup032_count,nineSetLRLRLR_count]

def nineSetLRLRRL : List Tuple := nineGroup035Rows ++ nineGroup036Rows
theorem nineSetLRLRRL_ok : Good nine nineSetLRLRRL := link nineGroup035_ok nineGroup036_ok
theorem nineSetLRLRRL_count : nineSetLRLRRL.length=570 := by
  rw [nineSetLRLRRL,List.length_append,nineGroup035_count,nineGroup036_count]

def nineSetLRLRRR : List Tuple := nineGroup037Rows ++ nineGroup038Rows
theorem nineSetLRLRRR_ok : Good nine nineSetLRLRRR := link nineGroup037_ok nineGroup038_ok
theorem nineSetLRLRRR_count : nineSetLRLRRR.length=412 := by
  rw [nineSetLRLRRR,List.length_append,nineGroup037_count,nineGroup038_count]

def nineSetLRLRR : List Tuple := nineSetLRLRRL ++ nineSetLRLRRR
theorem nineSetLRLRR_ok : Good nine nineSetLRLRR := link nineSetLRLRRL_ok nineSetLRLRRR_ok
theorem nineSetLRLRR_count : nineSetLRLRR.length=982 := by
  rw [nineSetLRLRR,List.length_append,nineSetLRLRRL_count,nineSetLRLRRR_count]

def nineSetLRLR : List Tuple := nineSetLRLRL ++ nineSetLRLRR
theorem nineSetLRLR_ok : Good nine nineSetLRLR := link nineSetLRLRL_ok nineSetLRLRR_ok
theorem nineSetLRLR_count : nineSetLRLR.length=1823 := by
  rw [nineSetLRLR,List.length_append,nineSetLRLRL_count,nineSetLRLRR_count]

def nineSetLRL : List Tuple := nineSetLRLL ++ nineSetLRLR
theorem nineSetLRL_ok : Good nine nineSetLRL := link nineSetLRLL_ok nineSetLRLR_ok
theorem nineSetLRL_count : nineSetLRL.length=3636 := by
  rw [nineSetLRL,List.length_append,nineSetLRLL_count,nineSetLRLR_count]

def nineSetLRRLLR : List Tuple := nineGroup040Rows ++ nineGroup041Rows
theorem nineSetLRRLLR_ok : Good nine nineSetLRRLLR := link nineGroup040_ok nineGroup041_ok
theorem nineSetLRRLLR_count : nineSetLRRLLR.length=567 := by
  rw [nineSetLRRLLR,List.length_append,nineGroup040_count,nineGroup041_count]

def nineSetLRRLL : List Tuple := nineGroup039Rows ++ nineSetLRRLLR
theorem nineSetLRRLL_ok : Good nine nineSetLRRLL := link nineGroup039_ok nineSetLRRLLR_ok
theorem nineSetLRRLL_count : nineSetLRRLL.length=772 := by
  rw [nineSetLRRLL,List.length_append,nineGroup039_count,nineSetLRRLLR_count]

def nineSetLRRLRL : List Tuple := nineGroup042Rows ++ nineGroup043Rows
theorem nineSetLRRLRL_ok : Good nine nineSetLRRLRL := link nineGroup042_ok nineGroup043_ok
theorem nineSetLRRLRL_count : nineSetLRRLRL.length=624 := by
  rw [nineSetLRRLRL,List.length_append,nineGroup042_count,nineGroup043_count]

def nineSetLRRLRR : List Tuple := nineGroup044Rows ++ nineGroup045Rows
theorem nineSetLRRLRR_ok : Good nine nineSetLRRLRR := link nineGroup044_ok nineGroup045_ok
theorem nineSetLRRLRR_count : nineSetLRRLRR.length=432 := by
  rw [nineSetLRRLRR,List.length_append,nineGroup044_count,nineGroup045_count]

def nineSetLRRLR : List Tuple := nineSetLRRLRL ++ nineSetLRRLRR
theorem nineSetLRRLR_ok : Good nine nineSetLRRLR := link nineSetLRRLRL_ok nineSetLRRLRR_ok
theorem nineSetLRRLR_count : nineSetLRRLR.length=1056 := by
  rw [nineSetLRRLR,List.length_append,nineSetLRRLRL_count,nineSetLRRLRR_count]

def nineSetLRRL : List Tuple := nineSetLRRLL ++ nineSetLRRLR
theorem nineSetLRRL_ok : Good nine nineSetLRRL := link nineSetLRRLL_ok nineSetLRRLR_ok
theorem nineSetLRRL_count : nineSetLRRL.length=1828 := by
  rw [nineSetLRRL,List.length_append,nineSetLRRLL_count,nineSetLRRLR_count]

def nineSetLRRRLR : List Tuple := nineGroup047Rows ++ nineGroup048Rows
theorem nineSetLRRRLR_ok : Good nine nineSetLRRRLR := link nineGroup047_ok nineGroup048_ok
theorem nineSetLRRRLR_count : nineSetLRRRLR.length=622 := by
  rw [nineSetLRRRLR,List.length_append,nineGroup047_count,nineGroup048_count]

def nineSetLRRRL : List Tuple := nineGroup046Rows ++ nineSetLRRRLR
theorem nineSetLRRRL_ok : Good nine nineSetLRRRL := link nineGroup046_ok nineSetLRRRLR_ok
theorem nineSetLRRRL_count : nineSetLRRRL.length=943 := by
  rw [nineSetLRRRL,List.length_append,nineGroup046_count,nineSetLRRRLR_count]

def nineSetLRRRRL : List Tuple := nineGroup049Rows ++ nineGroup050Rows
theorem nineSetLRRRRL_ok : Good nine nineSetLRRRRL := link nineGroup049_ok nineGroup050_ok
theorem nineSetLRRRRL_count : nineSetLRRRRL.length=695 := by
  rw [nineSetLRRRRL,List.length_append,nineGroup049_count,nineGroup050_count]

def nineSetLRRRRR : List Tuple := nineGroup051Rows ++ nineGroup052Rows
theorem nineSetLRRRRR_ok : Good nine nineSetLRRRRR := link nineGroup051_ok nineGroup052_ok
theorem nineSetLRRRRR_count : nineSetLRRRRR.length=568 := by
  rw [nineSetLRRRRR,List.length_append,nineGroup051_count,nineGroup052_count]

def nineSetLRRRR : List Tuple := nineSetLRRRRL ++ nineSetLRRRRR
theorem nineSetLRRRR_ok : Good nine nineSetLRRRR := link nineSetLRRRRL_ok nineSetLRRRRR_ok
theorem nineSetLRRRR_count : nineSetLRRRR.length=1263 := by
  rw [nineSetLRRRR,List.length_append,nineSetLRRRRL_count,nineSetLRRRRR_count]

def nineSetLRRR : List Tuple := nineSetLRRRL ++ nineSetLRRRR
theorem nineSetLRRR_ok : Good nine nineSetLRRR := link nineSetLRRRL_ok nineSetLRRRR_ok
theorem nineSetLRRR_count : nineSetLRRR.length=2206 := by
  rw [nineSetLRRR,List.length_append,nineSetLRRRL_count,nineSetLRRRR_count]

def nineSetLRR : List Tuple := nineSetLRRL ++ nineSetLRRR
theorem nineSetLRR_ok : Good nine nineSetLRR := link nineSetLRRL_ok nineSetLRRR_ok
theorem nineSetLRR_count : nineSetLRR.length=4034 := by
  rw [nineSetLRR,List.length_append,nineSetLRRL_count,nineSetLRRR_count]

def nineSetLR : List Tuple := nineSetLRL ++ nineSetLRR
theorem nineSetLR_ok : Good nine nineSetLR := link nineSetLRL_ok nineSetLRR_ok
theorem nineSetLR_count : nineSetLR.length=7670 := by
  rw [nineSetLR,List.length_append,nineSetLRL_count,nineSetLRR_count]

def nineSetL : List Tuple := nineSetLL ++ nineSetLR
theorem nineSetL_ok : Good nine nineSetL := link nineSetLL_ok nineSetLR_ok
theorem nineSetL_count : nineSetL.length=15577 := by
  rw [nineSetL,List.length_append,nineSetLL_count,nineSetLR_count]

def nineSetRLLLLR : List Tuple := nineGroup054Rows ++ nineGroup055Rows
theorem nineSetRLLLLR_ok : Good nine nineSetRLLLLR := link nineGroup054_ok nineGroup055_ok
theorem nineSetRLLLLR_count : nineSetRLLLLR.length=615 := by
  rw [nineSetRLLLLR,List.length_append,nineGroup054_count,nineGroup055_count]

def nineSetRLLLL : List Tuple := nineGroup053Rows ++ nineSetRLLLLR
theorem nineSetRLLLL_ok : Good nine nineSetRLLLL := link nineGroup053_ok nineSetRLLLLR_ok
theorem nineSetRLLLL_count : nineSetRLLLL.length=912 := by
  rw [nineSetRLLLL,List.length_append,nineGroup053_count,nineSetRLLLLR_count]

def nineSetRLLLRR : List Tuple := nineGroup057Rows ++ nineGroup058Rows
theorem nineSetRLLLRR_ok : Good nine nineSetRLLLRR := link nineGroup057_ok nineGroup058_ok
theorem nineSetRLLLRR_count : nineSetRLLLRR.length=503 := by
  rw [nineSetRLLLRR,List.length_append,nineGroup057_count,nineGroup058_count]

def nineSetRLLLR : List Tuple := nineGroup056Rows ++ nineSetRLLLRR
theorem nineSetRLLLR_ok : Good nine nineSetRLLLR := link nineGroup056_ok nineSetRLLLRR_ok
theorem nineSetRLLLR_count : nineSetRLLLR.length=791 := by
  rw [nineSetRLLLR,List.length_append,nineGroup056_count,nineSetRLLLRR_count]

def nineSetRLLL : List Tuple := nineSetRLLLL ++ nineSetRLLLR
theorem nineSetRLLL_ok : Good nine nineSetRLLL := link nineSetRLLLL_ok nineSetRLLLR_ok
theorem nineSetRLLL_count : nineSetRLLL.length=1703 := by
  rw [nineSetRLLL,List.length_append,nineSetRLLLL_count,nineSetRLLLR_count]

def nineSetRLLRLR : List Tuple := nineGroup060Rows ++ nineGroup061Rows
theorem nineSetRLLRLR_ok : Good nine nineSetRLLRLR := link nineGroup060_ok nineGroup061_ok
theorem nineSetRLLRLR_count : nineSetRLLRLR.length=573 := by
  rw [nineSetRLLRLR,List.length_append,nineGroup060_count,nineGroup061_count]

def nineSetRLLRL : List Tuple := nineGroup059Rows ++ nineSetRLLRLR
theorem nineSetRLLRL_ok : Good nine nineSetRLLRL := link nineGroup059_ok nineSetRLLRLR_ok
theorem nineSetRLLRL_count : nineSetRLLRL.length=787 := by
  rw [nineSetRLLRL,List.length_append,nineGroup059_count,nineSetRLLRLR_count]

def nineSetRLLRRL : List Tuple := nineGroup062Rows ++ nineGroup063Rows
theorem nineSetRLLRRL_ok : Good nine nineSetRLLRRL := link nineGroup062_ok nineGroup063_ok
theorem nineSetRLLRRL_count : nineSetRLLRRL.length=565 := by
  rw [nineSetRLLRRL,List.length_append,nineGroup062_count,nineGroup063_count]

def nineSetRLLRRR : List Tuple := nineGroup064Rows ++ nineGroup065Rows
theorem nineSetRLLRRR_ok : Good nine nineSetRLLRRR := link nineGroup064_ok nineGroup065_ok
theorem nineSetRLLRRR_count : nineSetRLLRRR.length=613 := by
  rw [nineSetRLLRRR,List.length_append,nineGroup064_count,nineGroup065_count]

def nineSetRLLRR : List Tuple := nineSetRLLRRL ++ nineSetRLLRRR
theorem nineSetRLLRR_ok : Good nine nineSetRLLRR := link nineSetRLLRRL_ok nineSetRLLRRR_ok
theorem nineSetRLLRR_count : nineSetRLLRR.length=1178 := by
  rw [nineSetRLLRR,List.length_append,nineSetRLLRRL_count,nineSetRLLRRR_count]

def nineSetRLLR : List Tuple := nineSetRLLRL ++ nineSetRLLRR
theorem nineSetRLLR_ok : Good nine nineSetRLLR := link nineSetRLLRL_ok nineSetRLLRR_ok
theorem nineSetRLLR_count : nineSetRLLR.length=1965 := by
  rw [nineSetRLLR,List.length_append,nineSetRLLRL_count,nineSetRLLRR_count]

def nineSetRLL : List Tuple := nineSetRLLL ++ nineSetRLLR
theorem nineSetRLL_ok : Good nine nineSetRLL := link nineSetRLLL_ok nineSetRLLR_ok
theorem nineSetRLL_count : nineSetRLL.length=3668 := by
  rw [nineSetRLL,List.length_append,nineSetRLLL_count,nineSetRLLR_count]

def nineSetRLRLLR : List Tuple := nineGroup067Rows ++ nineGroup068Rows
theorem nineSetRLRLLR_ok : Good nine nineSetRLRLLR := link nineGroup067_ok nineGroup068_ok
theorem nineSetRLRLLR_count : nineSetRLRLLR.length=587 := by
  rw [nineSetRLRLLR,List.length_append,nineGroup067_count,nineGroup068_count]

def nineSetRLRLL : List Tuple := nineGroup066Rows ++ nineSetRLRLLR
theorem nineSetRLRLL_ok : Good nine nineSetRLRLL := link nineGroup066_ok nineSetRLRLLR_ok
theorem nineSetRLRLL_count : nineSetRLRLL.length=900 := by
  rw [nineSetRLRLL,List.length_append,nineGroup066_count,nineSetRLRLLR_count]

def nineSetRLRLRL : List Tuple := nineGroup069Rows ++ nineGroup070Rows
theorem nineSetRLRLRL_ok : Good nine nineSetRLRLRL := link nineGroup069_ok nineGroup070_ok
theorem nineSetRLRLRL_count : nineSetRLRLRL.length=586 := by
  rw [nineSetRLRLRL,List.length_append,nineGroup069_count,nineGroup070_count]

def nineSetRLRLRR : List Tuple := nineGroup071Rows ++ nineGroup072Rows
theorem nineSetRLRLRR_ok : Good nine nineSetRLRLRR := link nineGroup071_ok nineGroup072_ok
theorem nineSetRLRLRR_count : nineSetRLRLRR.length=576 := by
  rw [nineSetRLRLRR,List.length_append,nineGroup071_count,nineGroup072_count]

def nineSetRLRLR : List Tuple := nineSetRLRLRL ++ nineSetRLRLRR
theorem nineSetRLRLR_ok : Good nine nineSetRLRLR := link nineSetRLRLRL_ok nineSetRLRLRR_ok
theorem nineSetRLRLR_count : nineSetRLRLR.length=1162 := by
  rw [nineSetRLRLR,List.length_append,nineSetRLRLRL_count,nineSetRLRLRR_count]

def nineSetRLRL : List Tuple := nineSetRLRLL ++ nineSetRLRLR
theorem nineSetRLRL_ok : Good nine nineSetRLRL := link nineSetRLRLL_ok nineSetRLRLR_ok
theorem nineSetRLRL_count : nineSetRLRL.length=2062 := by
  rw [nineSetRLRL,List.length_append,nineSetRLRLL_count,nineSetRLRLR_count]

def nineSetRLRRLR : List Tuple := nineGroup074Rows ++ nineGroup075Rows
theorem nineSetRLRRLR_ok : Good nine nineSetRLRRLR := link nineGroup074_ok nineGroup075_ok
theorem nineSetRLRRLR_count : nineSetRLRRLR.length=516 := by
  rw [nineSetRLRRLR,List.length_append,nineGroup074_count,nineGroup075_count]

def nineSetRLRRL : List Tuple := nineGroup073Rows ++ nineSetRLRRLR
theorem nineSetRLRRL_ok : Good nine nineSetRLRRL := link nineGroup073_ok nineSetRLRRLR_ok
theorem nineSetRLRRL_count : nineSetRLRRL.length=846 := by
  rw [nineSetRLRRL,List.length_append,nineGroup073_count,nineSetRLRRLR_count]

def nineSetRLRRRL : List Tuple := nineGroup076Rows ++ nineGroup077Rows
theorem nineSetRLRRRL_ok : Good nine nineSetRLRRRL := link nineGroup076_ok nineGroup077_ok
theorem nineSetRLRRRL_count : nineSetRLRRRL.length=526 := by
  rw [nineSetRLRRRL,List.length_append,nineGroup076_count,nineGroup077_count]

def nineSetRLRRRR : List Tuple := nineGroup078Rows ++ nineGroup079Rows
theorem nineSetRLRRRR_ok : Good nine nineSetRLRRRR := link nineGroup078_ok nineGroup079_ok
theorem nineSetRLRRRR_count : nineSetRLRRRR.length=533 := by
  rw [nineSetRLRRRR,List.length_append,nineGroup078_count,nineGroup079_count]

def nineSetRLRRR : List Tuple := nineSetRLRRRL ++ nineSetRLRRRR
theorem nineSetRLRRR_ok : Good nine nineSetRLRRR := link nineSetRLRRRL_ok nineSetRLRRRR_ok
theorem nineSetRLRRR_count : nineSetRLRRR.length=1059 := by
  rw [nineSetRLRRR,List.length_append,nineSetRLRRRL_count,nineSetRLRRRR_count]

def nineSetRLRR : List Tuple := nineSetRLRRL ++ nineSetRLRRR
theorem nineSetRLRR_ok : Good nine nineSetRLRR := link nineSetRLRRL_ok nineSetRLRRR_ok
theorem nineSetRLRR_count : nineSetRLRR.length=1905 := by
  rw [nineSetRLRR,List.length_append,nineSetRLRRL_count,nineSetRLRRR_count]

def nineSetRLR : List Tuple := nineSetRLRL ++ nineSetRLRR
theorem nineSetRLR_ok : Good nine nineSetRLR := link nineSetRLRL_ok nineSetRLRR_ok
theorem nineSetRLR_count : nineSetRLR.length=3967 := by
  rw [nineSetRLR,List.length_append,nineSetRLRL_count,nineSetRLRR_count]

def nineSetRL : List Tuple := nineSetRLL ++ nineSetRLR
theorem nineSetRL_ok : Good nine nineSetRL := link nineSetRLL_ok nineSetRLR_ok
theorem nineSetRL_count : nineSetRL.length=7635 := by
  rw [nineSetRL,List.length_append,nineSetRLL_count,nineSetRLR_count]

def nineSetRRLLLR : List Tuple := nineGroup081Rows ++ nineGroup082Rows
theorem nineSetRRLLLR_ok : Good nine nineSetRRLLLR := link nineGroup081_ok nineGroup082_ok
theorem nineSetRRLLLR_count : nineSetRRLLLR.length=483 := by
  rw [nineSetRRLLLR,List.length_append,nineGroup081_count,nineGroup082_count]

def nineSetRRLLL : List Tuple := nineGroup080Rows ++ nineSetRRLLLR
theorem nineSetRRLLL_ok : Good nine nineSetRRLLL := link nineGroup080_ok nineSetRRLLLR_ok
theorem nineSetRRLLL_count : nineSetRRLLL.length=725 := by
  rw [nineSetRRLLL,List.length_append,nineGroup080_count,nineSetRRLLLR_count]

def nineSetRRLLRR : List Tuple := nineGroup084Rows ++ nineGroup085Rows
theorem nineSetRRLLRR_ok : Good nine nineSetRRLLRR := link nineGroup084_ok nineGroup085_ok
theorem nineSetRRLLRR_count : nineSetRRLLRR.length=493 := by
  rw [nineSetRRLLRR,List.length_append,nineGroup084_count,nineGroup085_count]

def nineSetRRLLR : List Tuple := nineGroup083Rows ++ nineSetRRLLRR
theorem nineSetRRLLR_ok : Good nine nineSetRRLLR := link nineGroup083_ok nineSetRRLLRR_ok
theorem nineSetRRLLR_count : nineSetRRLLR.length=727 := by
  rw [nineSetRRLLR,List.length_append,nineGroup083_count,nineSetRRLLRR_count]

def nineSetRRLL : List Tuple := nineSetRRLLL ++ nineSetRRLLR
theorem nineSetRRLL_ok : Good nine nineSetRRLL := link nineSetRRLLL_ok nineSetRRLLR_ok
theorem nineSetRRLL_count : nineSetRRLL.length=1452 := by
  rw [nineSetRRLL,List.length_append,nineSetRRLLL_count,nineSetRRLLR_count]

def nineSetRRLRLR : List Tuple := nineGroup087Rows ++ nineGroup088Rows
theorem nineSetRRLRLR_ok : Good nine nineSetRRLRLR := link nineGroup087_ok nineGroup088_ok
theorem nineSetRRLRLR_count : nineSetRRLRLR.length=432 := by
  rw [nineSetRRLRLR,List.length_append,nineGroup087_count,nineGroup088_count]

def nineSetRRLRL : List Tuple := nineGroup086Rows ++ nineSetRRLRLR
theorem nineSetRRLRL_ok : Good nine nineSetRRLRL := link nineGroup086_ok nineSetRRLRLR_ok
theorem nineSetRRLRL_count : nineSetRRLRL.length=751 := by
  rw [nineSetRRLRL,List.length_append,nineGroup086_count,nineSetRRLRLR_count]

def nineSetRRLRRL : List Tuple := nineBranch000Rows ++ nineBranch001Rows
theorem nineSetRRLRRL_ok : Good nine nineSetRRLRRL := link nineBranch000_ok nineBranch001_ok
theorem nineSetRRLRRL_count : nineSetRRLRRL.length=134 := by
  rw [nineSetRRLRRL,List.length_append,nineBranch000_count,nineBranch001_count]

def nineSetRRLRRR : List Tuple := nineBranch002Rows ++ nineBranch003Rows
theorem nineSetRRLRRR_ok : Good nine nineSetRRLRRR := link nineBranch002_ok nineBranch003_ok
theorem nineSetRRLRRR_count : nineSetRRLRRR.length=133 := by
  rw [nineSetRRLRRR,List.length_append,nineBranch002_count,nineBranch003_count]

def nineSetRRLRR : List Tuple := nineSetRRLRRL ++ nineSetRRLRRR
theorem nineSetRRLRR_ok : Good nine nineSetRRLRR := link nineSetRRLRRL_ok nineSetRRLRRR_ok
theorem nineSetRRLRR_count : nineSetRRLRR.length=267 := by
  rw [nineSetRRLRR,List.length_append,nineSetRRLRRL_count,nineSetRRLRRR_count]

def nineSetRRLR : List Tuple := nineSetRRLRL ++ nineSetRRLRR
theorem nineSetRRLR_ok : Good nine nineSetRRLR := link nineSetRRLRL_ok nineSetRRLRR_ok
theorem nineSetRRLR_count : nineSetRRLR.length=1018 := by
  rw [nineSetRRLR,List.length_append,nineSetRRLRL_count,nineSetRRLRR_count]

def nineSetRRL : List Tuple := nineSetRRLL ++ nineSetRRLR
theorem nineSetRRL_ok : Good nine nineSetRRL := link nineSetRRLL_ok nineSetRRLR_ok
theorem nineSetRRL_count : nineSetRRL.length=2470 := by
  rw [nineSetRRL,List.length_append,nineSetRRLL_count,nineSetRRLR_count]

def nineSetRRRLLR : List Tuple := nineBranch005Rows ++ nineBranch006Rows
theorem nineSetRRRLLR_ok : Good nine nineSetRRRLLR := link nineBranch005_ok nineBranch006_ok
theorem nineSetRRRLLR_count : nineSetRRRLLR.length=145 := by
  rw [nineSetRRRLLR,List.length_append,nineBranch005_count,nineBranch006_count]

def nineSetRRRLL : List Tuple := nineBranch004Rows ++ nineSetRRRLLR
theorem nineSetRRRLL_ok : Good nine nineSetRRRLL := link nineBranch004_ok nineSetRRRLLR_ok
theorem nineSetRRRLL_count : nineSetRRRLL.length=217 := by
  rw [nineSetRRRLL,List.length_append,nineBranch004_count,nineSetRRRLLR_count]

def nineSetRRRLRL : List Tuple := nineBranch007Rows ++ nineBranch008Rows
theorem nineSetRRRLRL_ok : Good nine nineSetRRRLRL := link nineBranch007_ok nineBranch008_ok
theorem nineSetRRRLRL_count : nineSetRRRLRL.length=150 := by
  rw [nineSetRRRLRL,List.length_append,nineBranch007_count,nineBranch008_count]

def nineSetRRRLRR : List Tuple := nineBranch009Rows ++ nineBranch010Rows
theorem nineSetRRRLRR_ok : Good nine nineSetRRRLRR := link nineBranch009_ok nineBranch010_ok
theorem nineSetRRRLRR_count : nineSetRRRLRR.length=152 := by
  rw [nineSetRRRLRR,List.length_append,nineBranch009_count,nineBranch010_count]

def nineSetRRRLR : List Tuple := nineSetRRRLRL ++ nineSetRRRLRR
theorem nineSetRRRLR_ok : Good nine nineSetRRRLR := link nineSetRRRLRL_ok nineSetRRRLRR_ok
theorem nineSetRRRLR_count : nineSetRRRLR.length=302 := by
  rw [nineSetRRRLR,List.length_append,nineSetRRRLRL_count,nineSetRRRLRR_count]

def nineSetRRRL : List Tuple := nineSetRRRLL ++ nineSetRRRLR
theorem nineSetRRRL_ok : Good nine nineSetRRRL := link nineSetRRRLL_ok nineSetRRRLR_ok
theorem nineSetRRRL_count : nineSetRRRL.length=519 := by
  rw [nineSetRRRL,List.length_append,nineSetRRRLL_count,nineSetRRRLR_count]

def nineSetRRRRLR : List Tuple := nineBranch012Rows ++ nineBranch013Rows
theorem nineSetRRRRLR_ok : Good nine nineSetRRRRLR := link nineBranch012_ok nineBranch013_ok
theorem nineSetRRRRLR_count : nineSetRRRRLR.length=139 := by
  rw [nineSetRRRRLR,List.length_append,nineBranch012_count,nineBranch013_count]

def nineSetRRRRL : List Tuple := nineBranch011Rows ++ nineSetRRRRLR
theorem nineSetRRRRL_ok : Good nine nineSetRRRRL := link nineBranch011_ok nineSetRRRRLR_ok
theorem nineSetRRRRL_count : nineSetRRRRL.length=214 := by
  rw [nineSetRRRRL,List.length_append,nineBranch011_count,nineSetRRRRLR_count]

def nineSetRRRRRL : List Tuple := nineBranch014Rows ++ nineBranch015Rows
theorem nineSetRRRRRL_ok : Good nine nineSetRRRRRL := link nineBranch014_ok nineBranch015_ok
theorem nineSetRRRRRL_count : nineSetRRRRRL.length=149 := by
  rw [nineSetRRRRRL,List.length_append,nineBranch014_count,nineBranch015_count]

def nineSetRRRRRR : List Tuple := nineBranch016Rows ++ nineBranch017Rows
theorem nineSetRRRRRR_ok : Good nine nineSetRRRRRR := link nineBranch016_ok nineBranch017_ok
theorem nineSetRRRRRR_count : nineSetRRRRRR.length=85 := by
  rw [nineSetRRRRRR,List.length_append,nineBranch016_count,nineBranch017_count]

def nineSetRRRRR : List Tuple := nineSetRRRRRL ++ nineSetRRRRRR
theorem nineSetRRRRR_ok : Good nine nineSetRRRRR := link nineSetRRRRRL_ok nineSetRRRRRR_ok
theorem nineSetRRRRR_count : nineSetRRRRR.length=234 := by
  rw [nineSetRRRRR,List.length_append,nineSetRRRRRL_count,nineSetRRRRRR_count]

def nineSetRRRR : List Tuple := nineSetRRRRL ++ nineSetRRRRR
theorem nineSetRRRR_ok : Good nine nineSetRRRR := link nineSetRRRRL_ok nineSetRRRRR_ok
theorem nineSetRRRR_count : nineSetRRRR.length=448 := by
  rw [nineSetRRRR,List.length_append,nineSetRRRRL_count,nineSetRRRRR_count]

def nineSetRRR : List Tuple := nineSetRRRL ++ nineSetRRRR
theorem nineSetRRR_ok : Good nine nineSetRRR := link nineSetRRRL_ok nineSetRRRR_ok
theorem nineSetRRR_count : nineSetRRR.length=967 := by
  rw [nineSetRRR,List.length_append,nineSetRRRL_count,nineSetRRRR_count]

def nineSetRR : List Tuple := nineSetRRL ++ nineSetRRR
theorem nineSetRR_ok : Good nine nineSetRR := link nineSetRRL_ok nineSetRRR_ok
theorem nineSetRR_count : nineSetRR.length=3437 := by
  rw [nineSetRR,List.length_append,nineSetRRL_count,nineSetRRR_count]

def nineSetR : List Tuple := nineSetRL ++ nineSetRR
theorem nineSetR_ok : Good nine nineSetR := link nineSetRL_ok nineSetRR_ok
theorem nineSetR_count : nineSetR.length=11072 := by
  rw [nineSetR,List.length_append,nineSetRL_count,nineSetRR_count]

def nineSet : List Tuple := nineSetL ++ nineSetR
theorem nineSet_ok : Good nine nineSet := link nineSetL_ok nineSetR_ok
theorem nineSet_count : nineSet.length=26649 := by
  rw [nineSet,List.length_append,nineSetL_count,nineSetR_count]


end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
