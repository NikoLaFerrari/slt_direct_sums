"""Necessary initial rounds of simultaneous singleton-fiber peeling."""
from collections import defaultdict
from itertools import combinations


def add_peeling(form, observed, rounds):
    words=list(observed)
    groups=[]
    for i in range(4):
        lines=defaultdict(list)
        for word in words:
            lines[word[:i]+word[i+1:]].append(word)
        groups.append(lines)
    previous=observed
    for _ in range(rounds):
        current={}
        removed=[]
        for word,v in previous.items():
            axes=[]
            for i,groups_i in enumerate(groups):
                neighbors=[previous[u] for u in groups_i[word[:i]+word[i+1:]] if u!=word]
                if not neighbors:
                    axes=[None]
                    break
                if len(neighbors)==1:
                    axes.append(neighbors[0])
                else:
                    active=form.var()
                    form.add(-active,*neighbors)
                    for n in neighbors:form.add(-n,active)
                    axes.append(active)
            retained=form.var()
            if None in axes:
                form.add(-retained)
            else:
                for n in [v,*axes]:form.add(-retained,n)
                form.add(retained,-v,*(-n for n in axes))
            current[word]=retained
            lost=form.var()
            form.add(-lost,v)
            form.add(-lost,-retained)
            removed.append(lost)
        # A nonempty peelable set strictly shrinks in this synchronous round.
        any_removed=form.var()
        form.add(-any_removed,*removed)
        for v in set(previous.values()):form.add(-v,any_removed)
        previous=current
