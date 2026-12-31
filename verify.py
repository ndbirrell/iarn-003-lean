"""Run in a fresh copy after reading the code. Python 3.10+, Git and pinned Lean via elan."""
from pathlib import Path
import sys, os, hashlib, subprocess, json, re
root=Path(__file__).resolve().parent
os.chdir(root)
def read(n):return Path(n).read_text(encoding='utf-8')
def require(ok,s):
    if not ok:raise SystemExit(s)
def check_hashes():
    expected={}
    for line in read('SHA256.txt').splitlines():
        h,n=line.split('  ',1)
        p=Path(n).resolve()
        require(p.is_relative_to(root) and n not in expected and p.is_file(),n)
        require(hashlib.sha256(p.read_bytes()).hexdigest()==h,'Changed: '+n)
        expected[n]=h
    actual={p.as_posix() for p in Path('.').rglob('*.lean') if '.lake' not in p.parts and '.git' not in p.parts}
    require(actual=={n for n in expected if n.endswith('.lean')},'Lean source inventory differs')
def audit(data):
    names=re.findall(r'^#print axioms (\S+)',read('Audit.lean'),re.M)
    rows=re.findall(r"^'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",data,re.M)
    require(len(names)==len(set(names))==len(rows)==1436,'Unexpected audit size')
    require(set(names)=={n for n,d in rows},'Unexpected declarations')
    for n,d in rows:require(set(d.replace(' ','').split(','))-{''} <= {'propext','Classical.choice','Quot.sound'},n)
    require(not re.search(r'(error|warning):',data),'Inspect build warnings')
    print('1,436 named declarations checked under the standard axiom policy.')
def signatures(data):
    names=json.loads(read('formalization.yaml'))['status']['main_results']
    names=[n['declaration'] for n in names][2:-1]
    require(len(names)==88 and data.splitlines()==['same '+n for n in names],
            'Original theorem types require inspection')
    print('All 88 theorem types match the original library after namespace translation.')
check_hashes()
mods=set()
for p in [Path('Birrell.lean'),*Path('Birrell').glob('*.lean'),Path('Solution.lean')]:
    t=read(p)
    require(not re.search(r'\b(?:sorry|sorryAx|admit|native_decide)\b|^\s*(?:axiom|unsafe|opaque)\b',t,re.M),str(p))
    mods.update(re.findall(r'^(?:public )?import (Mathlib\.[.\w]+)',t,re.M))
print('Source inventory verified.',flush=True)
os.environ.setdefault('LEAN_NUM_THREADS','2')
if sys.argv[1:]==['--inspect']:
    audit(read('evidence/audit.txt'))
    signatures(read('evidence/types.txt'))
    print('Read saved evidence only. No Lean run.')
elif sys.argv[1:]==['--cache']:
    subprocess.run(['lake','exe','cache','get',*sorted(mods)],check=True)
elif not sys.argv[1:]:
    version=subprocess.check_output(['lake','env','lean','--version'],encoding='utf8')
    require('4.37.0' in version and '8ace68f' in version,'Check the pinned Lean version')
    roots=re.findall(r'^import (\S+)',read('Audit.lean'),re.M)
    subprocess.run(['lake','build',*roots],check=True)
    data=subprocess.check_output(['lake','env','lean','Audit.lean'],encoding='utf8')
    out=Path('local-run')
    out.mkdir(exist_ok=True)
    (out/'audit.txt').write_text(data,encoding='utf8')
    audit(data)
    types=subprocess.check_output(['lake','env','lean','Types.lean'],encoding='utf8')
    (out/'types.txt').write_text(types,encoding='utf8')
    signatures(types)
    print('Local proof replay passed. Check the independent statements in the comparator package.')
else:raise SystemExit('Usage: python verify.py [--inspect|--cache]')
