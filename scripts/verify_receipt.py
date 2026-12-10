#!/usr/bin/env python3
"""Check returned evidence against the actual guarded inputs and output hashes."""
from pathlib import Path
import hashlib,json,sys
sys.dont_write_bytecode=True
from check_inputs import guarded_inputs
root=Path(__file__).resolve().parents[1]
receipt=json.loads((root/'verification'/'run-receipt.json').read_text(encoding='utf-8'))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
fail=[]
if guarded_inputs()!=receipt['input_hashes']:
    fail.append('current complete input set differs from the checked input set')
for rel,digest in receipt['input_hashes'].items():
    if sha(root/rel)!=digest: fail.append('input hash mismatch: '+rel)
for step in receipt['steps']:
    if sha(root/step['output'])!=step['output_sha256']: fail.append('output hash mismatch: '+step['name'])
    if step['exit_code']!=0: fail.append('failed check: '+step['name'])
if not receipt['inputs_unchanged']: fail.append('inputs changed during checks')
if not receipt['passed']: fail.append('verification suite did not pass')
if len(receipt['steps'])!=6: fail.append('not all six stages completed')
result={'passed':not fail,'failures':fail,'checked_inputs':len(receipt['input_hashes']),
        'checked_output_files':len(receipt['steps']),
        'scope':receipt['scope']}
print(json.dumps(result,indent=2))
raise SystemExit(bool(fail))
