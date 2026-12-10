#!/usr/bin/env python3
"""Record actual tool versions, binary hashes and pinned dependency integrity."""
from pathlib import Path
import hashlib,json,subprocess,sys,platform,datetime
sys.dont_write_bytecode=True
from check_inputs import guarded_inputs
root=Path(__file__).resolve().parents[1]
def run(args,cwd=root):
 p=subprocess.run(args,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 print('$ '+' '.join(map(str,args)),flush=True)
 print(p.stdout,end='' if p.stdout.endswith('\n') else '\n',flush=True)
 if p.returncode:raise SystemExit(p.returncode)
 return p.stdout.strip()
print('UTC='+datetime.datetime.now(datetime.timezone.utc).isoformat())
print('PLATFORM='+platform.platform());print('PYTHON='+sys.version)
run(['lean','--version']);run(['lake','--version'])
prefix=Path(run(['lean','--print-prefix']))
for name in ['lean','lake','leanexport','leanchecker','nanoda_bin','con-ron']:
 p=prefix/'bin'/name
 if not p.is_file():raise SystemExit('missing checker: '+str(p))
 print('BINARY_SHA256 '+name+' '+hashlib.sha256(p.read_bytes()).hexdigest())
manifest=json.loads((root/'lake-manifest.json').read_text(encoding='utf-8-sig'))
for dep in manifest['packages']:
 p=root/manifest['packagesDir']/dep['name']
 if run(['git','rev-parse','HEAD'],p)!=dep['rev']:raise SystemExit('dependency HEAD mismatch: '+dep['name'])
 run(['git','diff','--exit-code','HEAD'],p)
 if run(['git','ls-files','--others','--exclude-standard','--','*.lean','lakefile.toml','lakefile.lean','lean-toolchain'],p):raise SystemExit('untracked dependency source: '+dep['name'])
mathlib=root/manifest['packagesDir']/'mathlib'
if (mathlib/'lean-toolchain').read_text().strip()!=(root/'lean-toolchain').read_text().strip():raise SystemExit('Mathlib/project toolchain mismatch')
print('PROJECT_MATHLIB_TOOLCHAIN_MATCH=PASS');print('DEPENDENCY_INTEGRITY=PASS')
files=guarded_inputs()
(root/'verification/checked-source-hashes.json').write_text(json.dumps(files,indent=2,sort_keys=True)+'\n',encoding='utf-8')
print('GUARDED_INPUT_COUNT='+str(len(files)))
