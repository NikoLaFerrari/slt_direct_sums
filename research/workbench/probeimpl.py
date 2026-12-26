from pathlib import Path
src=Path('v4stats.cpp').read_text()
src=src.replace('cnt passed[4];','cnt passed[7];\n'+Path('v4probe.txt').read_text())
src=src.replace('passed+4','passed+7')
src=src.replace('        nov[0][s][bl.c]++;\n        passed[1]++;','''        passed[1]++;
        if(!test.basic(m,n,k))return;
        passed[2]++;
        if(!test.rect())return;
        passed[3]++;
        if(!test.closure())return;
        passed[4]++;
        nov[0][s][bl.c]++;''')
Path('v4probe.cpp').write_text(src)
