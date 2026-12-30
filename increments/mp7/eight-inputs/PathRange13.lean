import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape13 : Tape := fun n => (if n < 5975 then (if n < 5916 then (if n < 5904 then (if n < 5895 then (if n < 5894 then 4777788626314764419587 else 131) else (if n < 5896 then 13828595 else (if n < 5903 then 499 else 131))) else (if n < 5913 then (if n < 5905 then 99 else (if n < 5907 then 99 else 99)) else (if n < 5914 then 26159184163969933068024751681353238084868964933 else (if n < 5915 then 83165765 else 1189)))) else (if n < 5928 then (if n < 5919 then (if n < 5917 then 85852277410562369 else (if n < 5918 then 321 else 305)) else (if n < 5920 then 14090743 else (if n < 5922 then 503 else 11529395474161396154961))) else (if n < 5967 then (if n < 5931 then 503 else (if n < 5934 then 4814682676596105871877 else 18153989)) else (if n < 5968 then 47383347 else (if n < 5970 then 819 else 18022915))))) else (if n < 6014 then (if n < 5997 then (if n < 5988 then (if n < 5976 then 131 else (if n < 5985 then 499 else 99)) else (if n < 5994 then 99 else (if n < 5995 then 13005004394827160290097 else 11600689))) else (if n < 6001 then (if n < 5998 then 13697521 else (if n < 6000 then 497 else 97)) else (if n < 6003 then 97 else (if n < 6009 then 4740894575208801829377 else 97)))) else (if n < 6030 then (if n < 6022 then (if n < 6017 then 129 else (if n < 6021 then 129 else 47252273)) else (if n < 6024 then 817 else (if n < 6027 then 497 else 97))) else (if n < 6075 then (if n < 6036 then 17891841 else (if n < 6041 then 97 else 129)) else (if n < 6076 then 33452842569975533405610781487230803296416224021753524241727576028230084447310381046523159156059426149145688747687478225 else (if n < 6077 then 54329347796042705 else 833))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange13 : Checked path 5889 6081 :=
  segment (t:=pathTape13) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
