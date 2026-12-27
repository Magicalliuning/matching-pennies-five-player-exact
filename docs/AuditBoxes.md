# 七、八边附加核验

在同目录执行 `python3 -O audit_boxes.py 7` 和 `python3 -O audit_boxes.py 8`。对照生成输入、表的单调性、图形计数、逐树闭合标志、节点与叶的等式并拒绝五类结构破坏与负对照。汇总为七边 80,468 节点、深度 23，八边 10,155,711 节点、深度 27。

这个附加检查无法单独验证每个分支的排除逻辑。实际重算仍须按 SevenEdges.md 和 EightEdges.md 编译 station.c，重跑并比较日志。
