import EightTables
namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

def sorted3 : List ℕ := [128, 168, 200, 224, 232, 234, 236, 248, 254]
set_option maxRecDepth 4000 in
lemma include3 {m : ℕ} (hm : m∈SevenEdgeWitData.f3List) : m∈sorted3 := by
  have h : SevenEdgeWitData.f3List.all (fun x => sorted3.contains x)=true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h m hm)

def sorted4 : List ℕ := [32768, 34944, 41088, 43008, 43136, 43144, 43168, 43648, 43688, 49280, 51200, 51328, 51336, 51392, 52352, 52424, 57344, 57472, 57504, 57536, 59392, 59520, 59528, 59552, 59560, 59584, 59592, 59616, 59904, 60032, 60040, 60064, 60072, 60074, 60096, 60104, 60128, 60136, 60416, 60544, 60552, 60576, 60584, 60608, 60616, 60620, 60640, 60648, 61056, 61088, 61096, 61120, 61128, 61152, 61160, 61162, 61164, 61568, 61664, 63488, 63616, 63624, 63648, 63656, 63680, 63688, 63712, 63720, 63728, 64128, 64136, 64168, 64192, 64200, 64224, 64232, 64234, 64248, 64640, 64648, 64672, 64680, 64712, 64736, 64744, 64748, 64760, 65024, 65152, 65160, 65184, 65192, 65194, 65216, 65224, 65228, 65248, 65256, 65258, 65260, 65262, 65264, 65272, 65274, 65276, 65408, 65448, 65480, 65504, 65512, 65514, 65516, 65528, 65534]
set_option maxRecDepth 4000 in
lemma include4 {m : ℕ} (hm : m∈SevenEdgeWitData.f4List) : m∈sorted4 := by
  have h : SevenEdgeWitData.f4List.all (fun x => sorted4.contains x)=true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h m hm)
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
