import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape12 : Tape := fun n => (if n < 1218 then (if n < 905 then (if n < 896 then (if n < 893 then 319565372520311141630968443672468055190424321152868919610782610230458565195799822811734936665193432242705641778002615998790768878215773301418191158766044516941657292399341902815001842915782062351614365933357530061319658780894081789694284932716420049827033633707189703687464181745799268450 else (if n < 894 then 47168729082120173847981 else 26748182553033611807226)) else (if n < 902 then (if n < 900 then 157092186 else 26600601845010135124466) else (if n < 903 then 145557666 else 1282))) else (if n < 963 then (if n < 919 then 1282 else (if n < 922 then 77882598790129945284190 else 3178)) else (if n < 1215 then (if n < 966 then 67719143391342748962935 else 185012343) else (if n < 1217 then 77071343992532088522370 else 3635)))) else (if n < 1233 then (if n < 1224 then (if n < 1220 then 87688474 else (if n < 1221 then 1338 else 4194)) else (if n < 1227 then (if n < 1226 then 87164194 else 1330) else (if n < 1230 then 1282 else 1474))) else (if n < 1243 then (if n < 1236 then 4170 else (if n < 1241 then 1482 else 3361)) else (if n < 1249 then (if n < 1246 then 249171210 else 3178) else (if n < 1261 then 4314 else 3802)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange12 : Checked matching 891 1269 :=
  segment (t:=matchingTape12) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
