/* Standalone RUP checker. Read DIMACS CNF followed by RUP additions on stdin.
   Every accepted proof ends by deriving the empty clause using unit propagation. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <ctype.h>

typedef struct { int *p, n, cap; } Vec;
typedef struct { int *p, n; } Clause;
static Vec *watch, units, trail;
static Clause *rows;
static int nrows, cap, nvars, contradiction;
static int8_t *value;

static void fail(const char *s) { fprintf(stderr, "%s\n", s); exit(2); }
static void *checked_alloc(void *p, size_t bytes) {
    void *q = realloc(p, bytes);
    if (!q) fail("memory allocation failed");
    return q;
}
static void push(Vec *v, int x) {
    if (v->n == v->cap) {
        v->cap = v->cap ? 2*v->cap : 4;
        v->p = checked_alloc(v->p, (size_t)v->cap * sizeof(int));
    }
    v->p[v->n++] = x;
}
static int idx(int lit) { return 2*abs(lit) + (lit < 0); }
static int signof(int lit) { return lit > 0 ? 1 : -1; }
static int state(int lit) { return signof(lit)*value[abs(lit)]; }
static int assign(int lit) {
    int current = state(lit);
    if (current) return current > 0;
    value[abs(lit)] = signof(lit);
    push(&trail, lit);
    return 1;
}
static int rup(const Vec *target) {
    for (int i=0; i<trail.n; ++i) value[abs(trail.p[i])] = 0;
    trail.n = 0;
    if (contradiction) return 1;
    for (int i=0; i<target->n; ++i) if (!assign(-target->p[i])) return 1;
    for (int i=0; i<units.n; ++i) if (!assign(units.p[i])) return 1;
    for (int j=0; j<trail.n; ++j) {
        int falsified = -trail.p[j];
        Vec *ws = &watch[idx(falsified)];
        for (int h=0; h<ws->n;) {
            int id = ws->p[h];
            Clause c = rows[id];
            if (c.p[0] == falsified) {
                c.p[0] = c.p[1]; c.p[1] = falsified;
            }
            if (c.p[1] != falsified) fail("invalid watch");
            if (state(c.p[0]) > 0) { ++h; continue; }
            int k=2;
            while (k<c.n && state(c.p[k])<0) ++k;
            if (k<c.n) {
                c.p[1] = c.p[k]; c.p[k] = falsified;
                push(&watch[idx(c.p[1])], id);
                ws->p[h] = ws->p[--ws->n];
            } else {
                if (!assign(c.p[0])) return 1;
                ++h;
            }
        }
    }
    return 0;
}
static void add(const Vec *c) {
    if (!c->n) { contradiction=1; return; }
    if (c->n==1) { push(&units,c->p[0]); return; }
    if (nrows==cap) {
        cap = cap ? 2*cap : 256;
        rows = checked_alloc(rows,(size_t)cap*sizeof(Clause));
    }
    Clause *p = &rows[nrows];
    p->n=c->n;
    p->p = checked_alloc(NULL,(size_t)c->n*sizeof(int));
    memcpy(p->p,c->p,(size_t)c->n*sizeof(int));
    push(&watch[idx(c->p[0])],nrows);
    push(&watch[idx(c->p[1])],nrows++);
}
int main(void) {
    char *line=NULL; size_t length=0;
    int original=0, lineno=0, seen_empty=0;
    if (getline(&line,&length,stdin)<0 ||
        sscanf(line,"p cnf %d %d",&nvars,&original)!=2 ||
        nvars<0 || nvars>INT_MAX/2-1 || original<0) fail("invalid CNF header");
    watch=calloc(2*(size_t)nvars+2,sizeof(Vec));
    value=calloc((size_t)nvars+1,sizeof(int8_t));
    if (!watch || !value) fail("allocation failed");
    Vec row={0};
    while (getline(&line,&length,stdin)>=0) {
        int taut=0; char *s=line; row.n=0; ++lineno;
        for (;;) {
            while (isspace((unsigned char)*s)) ++s;
            char *end; long n=strtol(s,&end,10);
            if (end==s || n < -nvars || n>nvars) fail("invalid literal");
            s=end;
            if (!n) break;
            int k=0;
            for (; k<row.n; ++k) {
                if (row.p[k] == -(int)n) taut=1;
                if (row.p[k] == (int)n) break;
            }
            if (k==row.n) push(&row,(int)n);
        }
        while (isspace((unsigned char)*s)) ++s;
        if (*s) fail("unexpected clause suffix");
        if (taut) continue;
        if (lineno>original && !rup(&row)) {
            fprintf(stderr,"not RUP at proof line %d\n",lineno-original); return 1;
        }
        add(&row);
        if (lineno>original && !row.n) seen_empty=1;
    }
    if (!seen_empty) fail("no derived empty clause");
    puts("RUP verified");
    return 0;
}
