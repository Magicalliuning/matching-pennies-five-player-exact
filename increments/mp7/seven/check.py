"""Check Lean's axiom-query output. Only the three standard axioms are accepted."""
import re
import sys
from pathlib import Path

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
expected = re.findall(r'^#print axioms (\S+)', (Path(__file__).parent / 'src/CheckA12.lean').read_text(), re.M)
if len(results) != len(expected):
    raise SystemExit(f'Expected {len(expected)} axiom queries, found {len(results)}')
for (name, values), target in zip(results, expected):
    if not (name == target or name.endswith('.' + target)):
        raise SystemExit(f'Expected {target}, got {name}')
    extra = {v.strip() for v in values.split(',')} - allowed
    if extra:
        raise SystemExit(f'Unexpected dependencies for {name}: {extra}')
print(f'{len(results)} axiom queries checked.')
