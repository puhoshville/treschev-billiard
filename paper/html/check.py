#!/usr/bin/env python3
"""Checks of the finished page: ids, internal links, ids used by the figures, and (if node is installed) every formula in KaTeX."""
import re, os, sys, html, json, shutil, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
s = open(os.path.join(os.path.dirname(HERE), 'treschev-convergence.html')).read()
body = s[s.index('<body>'):s.index('</main>')]; script = s[s.rindex('<script>'):]
ids = re.findall(r'\bid="([^"]+)"', body); links = re.findall(r'href="#([^"]+)"', body)
dup = {i for i in ids if ids.count(i) > 1}; broken = {h for h in links if h not in ids}
used = {x for t in re.findall(r"\$\('(\w+)'\)|chart\('(\w+)'|lg: '(\w+)'", script) for x in t if x}
missing = {x for x in used if x not in s.replace(script, '').split('id="', 1)[1] and x not in ('tip', 'pop')}
print(len(ids), 'ids, duplicates:', dup or 'none'); print(len(links), 'links, broken:', broken or 'none'); print('missing for the figures:', missing or 'none')
F = [(html.unescape(t), False) for t in re.findall(r'<span class="m">([^<]*)</span>', body)] + \
    [(html.unescape(t), True) for t in re.findall(r'<div class="m d">([^<]*)</div>', body)]
code = 0
if shutil.which('node'): code = subprocess.run(['node', os.path.join(HERE, 'katexcheck.js')], input=json.dumps(F), text=True).returncode
else: print('node not found: formulas not checked')
sys.exit(bool(dup or broken or missing or code))
