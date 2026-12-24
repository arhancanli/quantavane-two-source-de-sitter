# The programs of this folder against those of interval-tests-86b (SHA-256 of the files there). Only the limit DEPTH of first.cpp may differ. Standard library only.
import hashlib, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
OLD = {'first.cpp': '5b20a300af9450f60c7828f4f7b17d7fff8313e6c741cfb0d041a7a8586d87c2', 'second.py': 'e1406fef7d63f57498dca5d20afab8355760276d242d8acba697711fe8a5000b',
       'identities.py': 'd5fdef9cdd063cbd033f1cc7904c47deef54387fdf1ea291669635b7f96e0368', 'arithmetic.py': '52b9931dd952ff903cf64354826a841fb83f4e84ae7049def0dbe060d4310400', 'arithmetic.cpp': '1d8f2689dc99e22b7561b7c29a419cb45a8a0d7daaa9018c4ba73d1a7e02ea21'}
bad = 0
for name, want in OLD.items():
    s = open(os.path.join(HERE, name), encoding='utf-8', newline='').read(); note = 'byte for byte the file of 86b'
    if name == 'first.cpp':                # take the three lines with DEPTH out and write 12 again
        a = s.index('#ifndef DEPTH\n'); b = s.index('#endif\n', a) + 7; block = s[a:b].split('\n'); s = s[:a] + s[b:]
        fine = len(block) == 4 and block[1].startswith('#define DEPTH 20 //') and s.count('C,DEPTH,K') == 2; s = s.replace('C,DEPTH,K', 'C,12,K'); note = 'with 12 instead of DEPTH = 20 in two calls: byte for byte the file of 86b'
    else: fine = True
    ok = fine and hashlib.sha256(s.encode('utf-8')).hexdigest() == want; bad += not ok; print('%-15s %s' % (name, note if ok else 'DIFFERENT'))
print('RESULT same programs', 'OPEN' if bad else 'PASSED'); sys.exit(1 if bad else 0)
