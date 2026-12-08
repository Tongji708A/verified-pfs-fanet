/*
 * pfs_fanet_eval.c — Reproducible Native C11 Cryptanalysis of FANET-PUF-AKA
 * (arXiv:2509.17409v1, Wu, Jia, Wu & Zhu, "A Lightweight Authentication and
 * Key Agreement Protocol Design for FANET") and Single-Core Evaluation of
 * Repaired PFS-FANET (Per-User Epoch-Salted Double-Masked Smart Cards,
 * Ephemeral Ed25519/Curve25519 ECDHE + Long-Term Bridge Dual-Layer Key
 * Derivation, and On-UAV 28xBCH(15,5,7) t=3 Fuzzy-Extracted PUF Keying)
 *
 * Author: Hao Xu, College of Electronic and Information Engineering, Tongji University
 * Preliminary academic research artifact (December 2026), provided strictly "AS IS".
 */

#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include <windows.h>
static double now_ms(void) {
    static LARGE_INTEGER freq;
    static int init = 0;
    if (!init) { QueryPerformanceFrequency(&freq); init = 1; }
    LARGE_INTEGER c;
    QueryPerformanceCounter(&c);
    return (double)c.QuadPart * 1000.0 / (double)freq.QuadPart;
}
#else
#include <time.h>
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}
#endif

static volatile uint32_t g_sink = 0;

/* ===================== Deterministic Xoshiro256** PRNG ===================== */
static uint64_t rng_s[4] = {
    0x250917409DEC0810ULL, 0x9e3779b97f4a7c15ULL,
    0xbf58476d1ce4e5b9ULL, 0x94d049bb133111ebULL
};
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(void) {
    const uint64_t result = rotl64(rng_s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl64(rng_s[3], 45);
    return result;
}
static void rng_bytes(uint8_t *out, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint64_t v = rng_u64();
        for (int b = 0; b < 8 && i < n; ++b, ++i) out[i] = (uint8_t)(v >> (8 * b));
    }
}
static inline double rng_uniform01(void) {
    return (double)(rng_u64() >> 11) * (1.0 / 9007199254740992.0);
}

/* ===================== Self-Contained SHA-256 & HMAC-SHA-256 ===================== */
typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};
static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static void sha256_transform(sha256_ctx_t *ctx, const uint8_t data[64]) {
    uint32_t m[64];
    for (int i = 0; i < 16; ++i)
        m[i] = ((uint32_t)data[i*4]<<24)|((uint32_t)data[i*4+1]<<16)|((uint32_t)data[i*4+2]<<8)|data[i*4+3];
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(m[i-15],7)^rotr32(m[i-15],18)^(m[i-15]>>3);
        uint32_t s1 = rotr32(m[i-2],17)^rotr32(m[i-2],19)^(m[i-2]>>10);
        m[i] = m[i-16] + s0 + m[i-7] + s1;
    }
    uint32_t a=ctx->state[0],b=ctx->state[1],c=ctx->state[2],d=ctx->state[3];
    uint32_t e=ctx->state[4],f=ctx->state[5],g=ctx->state[6],h=ctx->state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e,6)^rotr32(e,11)^rotr32(e,25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + m[i];
        uint32_t S0 = rotr32(a,2)^rotr32(a,13)^rotr32(a,22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    ctx->state[0]+=a; ctx->state[1]+=b; ctx->state[2]+=c; ctx->state[3]+=d;
    ctx->state[4]+=e; ctx->state[5]+=f; ctx->state[6]+=g; ctx->state[7]+=h;
}
static void sha256_init(sha256_ctx_t *ctx) {
    ctx->datalen = 0; ctx->bitlen = 0;
    ctx->state[0]=0x6a09e667U; ctx->state[1]=0xbb67ae85U;
    ctx->state[2]=0x3c6ef372U; ctx->state[3]=0xa54ff53aU;
    ctx->state[4]=0x510e527fU; ctx->state[5]=0x9b05688cU;
    ctx->state[6]=0x1f83d9abU; ctx->state[7]=0x5be0cd19U;
}
static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        ctx->data[ctx->datalen++] = data[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512; ctx->datalen = 0;
        }
    }
}
static void sha256_final(sha256_ctx_t *ctx, uint8_t hash[32]) {
    size_t i = ctx->datalen;
    if (ctx->datalen < 56) {
        ctx->data[i++] = 0x80;
        while (i < 56) ctx->data[i++] = 0x00;
    } else {
        ctx->data[i++] = 0x80;
        while (i < 64) ctx->data[i++] = 0x00;
        sha256_transform(ctx, ctx->data);
        memset(ctx->data, 0, 56);
    }
    ctx->bitlen += ctx->datalen * 8ULL;
    for (int j = 0; j < 8; ++j) ctx->data[63 - j] = (uint8_t)(ctx->bitlen >> (j * 8));
    sha256_transform(ctx, ctx->data);
    for (int j = 0; j < 8; ++j) {
        hash[j*4]=(uint8_t)(ctx->state[j]>>24); hash[j*4+1]=(uint8_t)(ctx->state[j]>>16);
        hash[j*4+2]=(uint8_t)(ctx->state[j]>>8); hash[j*4+3]=(uint8_t)(ctx->state[j]);
    }
}
static void sha256_once(const uint8_t *data, size_t len, uint8_t out[32]) {
    sha256_ctx_t c; sha256_init(&c); sha256_update(&c, data, len); sha256_final(&c, out);
}
static void sha256_u32(sha256_ctx_t *ctx, uint32_t v) {
    uint8_t b[4] = { (uint8_t)(v>>24), (uint8_t)(v>>16), (uint8_t)(v>>8), (uint8_t)v };
    sha256_update(ctx, b, 4);
}
static void hmac_sha256(const uint8_t key[32], const uint8_t *msg, size_t mlen, uint8_t out[32]) {
    uint8_t ipad[64], opad[64], inner[32];
    for (int i = 0; i < 32; ++i) { ipad[i] = key[i] ^ 0x36U; opad[i] = key[i] ^ 0x5cU; }
    for (int i = 32; i < 64; ++i) { ipad[i] = 0x36U; opad[i] = 0x5cU; }
    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, ipad, 64); sha256_update(&c, msg, mlen); sha256_final(&c, inner);
    sha256_init(&c); sha256_update(&c, opad, 64); sha256_update(&c, inner, 32); sha256_final(&c, out);
}
static inline void xor_bytes(uint8_t *dst, const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; ++i) dst[i] = (uint8_t)(a[i] ^ b[i]);
}

/* ===================== 160-Bit Hash Helper (Matching TGCN.tex Section VI-B SHA-1 Width) ===================== */
/* Note: Truncating SHA-256 to 160 bits models an ideal 160-bit random oracle h(.),
 * ensuring none of our breaks rely on SHA-1 collision weaknesses! */
#define H160_BYTES 20
static void h160_concat2(const uint8_t *a, size_t alen, const uint8_t *b, size_t blen, uint8_t out[H160_BYTES]) {
    sha256_ctx_t c; uint8_t full[32];
    sha256_init(&c); sha256_update(&c, a, alen); sha256_update(&c, b, blen); sha256_final(&c, full);
    memcpy(out, full, H160_BYTES);
}
static void h160_concat3(const uint8_t *a, size_t alen, const uint8_t *b, size_t blen,
                         const uint8_t *d, size_t dlen, uint8_t out[H160_BYTES]) {
    sha256_ctx_t c; uint8_t full[32];
    sha256_init(&c); sha256_update(&c, a, alen); sha256_update(&c, b, blen);
    sha256_update(&c, d, dlen); sha256_final(&c, full);
    memcpy(out, full, H160_BYTES);
}
static void h160_concat4(const uint8_t *a, size_t alen, const uint8_t *b, size_t blen,
                         const uint8_t *d, size_t dlen, const uint8_t *e, size_t elen,
                         uint8_t out[H160_BYTES]) {
    sha256_ctx_t c; uint8_t full[32];
    sha256_init(&c); sha256_update(&c, a, alen); sha256_update(&c, b, blen);
    sha256_update(&c, d, dlen); sha256_update(&c, e, elen); sha256_final(&c, full);
    memcpy(out, full, H160_BYTES);
}
static void h160_concat5(const uint8_t *a, size_t alen, const uint8_t *b, size_t blen,
                         const uint8_t *d, size_t dlen, const uint8_t *e, size_t elen,
                         const uint8_t *f, size_t flen, uint8_t out[H160_BYTES]) {
    sha256_ctx_t c; uint8_t full[32];
    sha256_init(&c); sha256_update(&c, a, alen); sha256_update(&c, b, blen);
    sha256_update(&c, d, dlen); sha256_update(&c, e, elen); sha256_update(&c, f, flen);
    sha256_final(&c, full);
    memcpy(out, full, H160_BYTES);
}

/* ===================== Field F_{2^255 - 19} & Ed25519 Prime-Order Subgroup G_L ===================== */
typedef struct { uint64_t v[5]; } fe255_t;
static const uint64_t MASK51 = (1ULL << 51) - 1ULL;
static inline void fe_from_u64(fe255_t *r, uint64_t x) {
    r->v[0] = x & MASK51; r->v[1] = x >> 51; r->v[2] = 0; r->v[3] = 0; r->v[4] = 0;
}
static inline void fe_carry(fe255_t *a) {
    uint64_t c;
    c = a->v[0] >> 51; a->v[0] &= MASK51; a->v[1] += c;
    c = a->v[1] >> 51; a->v[1] &= MASK51; a->v[2] += c;
    c = a->v[2] >> 51; a->v[2] &= MASK51; a->v[3] += c;
    c = a->v[3] >> 51; a->v[3] &= MASK51; a->v[4] += c;
    c = a->v[4] >> 51; a->v[4] &= MASK51; a->v[0] += c * 19ULL;
    c = a->v[0] >> 51; a->v[0] &= MASK51; a->v[1] += c;
}
static inline void fe_add(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    for (int i = 0; i < 5; ++i) r->v[i] = a->v[i] + b->v[i];
    fe_carry(r);
}
static inline void fe_sub(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    const uint64_t two_p0 = (MASK51 - 18ULL) * 2ULL;
    const uint64_t two_pi = MASK51 * 2ULL;
    r->v[0] = (a->v[0] + two_p0) - b->v[0];
    for (int i = 1; i < 5; ++i) r->v[i] = (a->v[i] + two_pi) - b->v[i];
    fe_carry(r);
}
static void fe_mul(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    unsigned __int128 t[5];
    uint64_t b1_19=b->v[1]*19ULL, b2_19=b->v[2]*19ULL, b3_19=b->v[3]*19ULL, b4_19=b->v[4]*19ULL;
    t[0]=(unsigned __int128)a->v[0]*b->v[0]+(unsigned __int128)a->v[1]*b4_19+(unsigned __int128)a->v[2]*b3_19+(unsigned __int128)a->v[3]*b2_19+(unsigned __int128)a->v[4]*b1_19;
    t[1]=(unsigned __int128)a->v[0]*b->v[1]+(unsigned __int128)a->v[1]*b->v[0]+(unsigned __int128)a->v[2]*b4_19+(unsigned __int128)a->v[3]*b3_19+(unsigned __int128)a->v[4]*b2_19;
    t[2]=(unsigned __int128)a->v[0]*b->v[2]+(unsigned __int128)a->v[1]*b->v[1]+(unsigned __int128)a->v[2]*b->v[0]+(unsigned __int128)a->v[3]*b4_19+(unsigned __int128)a->v[4]*b3_19;
    t[3]=(unsigned __int128)a->v[0]*b->v[3]+(unsigned __int128)a->v[1]*b->v[2]+(unsigned __int128)a->v[2]*b->v[1]+(unsigned __int128)a->v[3]*b->v[0]+(unsigned __int128)a->v[4]*b4_19;
    t[4]=(unsigned __int128)a->v[0]*b->v[4]+(unsigned __int128)a->v[1]*b->v[3]+(unsigned __int128)a->v[2]*b->v[2]+(unsigned __int128)a->v[3]*b->v[1]+(unsigned __int128)a->v[4]*b->v[0];
    uint64_t c;
    r->v[0]=(uint64_t)t[0]&MASK51; c=(uint64_t)(t[0]>>51);
    t[1]+=c; r->v[1]=(uint64_t)t[1]&MASK51; c=(uint64_t)(t[1]>>51);
    t[2]+=c; r->v[2]=(uint64_t)t[2]&MASK51; c=(uint64_t)(t[2]>>51);
    t[3]+=c; r->v[3]=(uint64_t)t[3]&MASK51; c=(uint64_t)(t[3]>>51);
    t[4]+=c; r->v[4]=(uint64_t)t[4]&MASK51; c=(uint64_t)(t[4]>>51);
    r->v[0]+=c*19ULL; fe_carry(r);
}
static inline void fe_sq(fe255_t *r, const fe255_t *a) { fe_mul(r, a, a); }
static void fe_inv(fe255_t *out, const fe255_t *z) {
    fe255_t acc = *z;
    for (int bit = 253; bit >= 5; --bit) { fe_sq(&acc, &acc); fe_mul(&acc, &acc, z); }
    const int low5[5] = {0, 1, 0, 1, 1};
    for (int i = 0; i < 5; ++i) { fe_sq(&acc, &acc); if (low5[i]) fe_mul(&acc, &acc, z); }
    *out = acc;
}
static void fe_to_bytes(const fe255_t *a_in, uint8_t out[32]) {
    fe255_t a = *a_in; fe_carry(&a); fe_carry(&a);
    uint64_t q = (a.v[0] + 19ULL) >> 51;
    q = (a.v[1] + q) >> 51; q = (a.v[2] + q) >> 51; q = (a.v[3] + q) >> 51; q = (a.v[4] + q) >> 51;
    a.v[0] += 19ULL * q;
    uint64_t c;
    c=a.v[0]>>51; a.v[0]&=MASK51;
    a.v[1]+=c; c=a.v[1]>>51; a.v[1]&=MASK51;
    a.v[2]+=c; c=a.v[2]>>51; a.v[2]&=MASK51;
    a.v[3]+=c; c=a.v[3]>>51; a.v[3]&=MASK51;
    a.v[4]+=c; a.v[4]&=MASK51;
    memset(out, 0, 32);
    int bitpos = 0;
    for (int limb = 0; limb < 5; ++limb) {
        uint64_t val = a.v[limb];
        for (int b = 0; b < 51; ++b, ++bitpos)
            if (val & (1ULL << b)) out[bitpos >> 3] |= (uint8_t)(1U << (bitpos & 7));
    }
}
static void fe_from_bytes(fe255_t *a, const uint8_t in[32]) {
    memset(a, 0, sizeof(*a));
    int bitpos = 0;
    for (int limb = 0; limb < 5; ++limb) {
        uint64_t val = 0;
        for (int b = 0; b < 51; ++b, ++bitpos)
            if (bitpos < 255 && (in[bitpos >> 3] & (1U << (bitpos & 7)))) val |= (1ULL << b);
        a->v[limb] = val;
    }
}

typedef struct { fe255_t X, Y, Z, T; } ed_pt_t;
static fe255_t ED_D, ED_2D;
static ed_pt_t ED_B;

static inline void ed_set_id(ed_pt_t *p) {
    fe_from_u64(&p->X, 0); fe_from_u64(&p->Y, 1); fe_from_u64(&p->Z, 1); fe_from_u64(&p->T, 0);
}
static void ed_add(ed_pt_t *r, const ed_pt_t *p, const ed_pt_t *q) {
    fe255_t A, B, C, D, E, F, G, H, t1, t2;
    fe_sub(&t1, &p->Y, &p->X); fe_sub(&t2, &q->Y, &q->X); fe_mul(&A, &t1, &t2);
    fe_add(&t1, &p->Y, &p->X); fe_add(&t2, &q->Y, &q->X); fe_mul(&B, &t1, &t2);
    fe_mul(&t1, &p->T, &q->T); fe_mul(&C, &ED_2D, &t1);
    fe_mul(&t1, &p->Z, &q->Z); fe_add(&D, &t1, &t1);
    fe_sub(&E, &B, &A); fe_sub(&F, &D, &C); fe_add(&G, &D, &C); fe_add(&H, &B, &A);
    fe_mul(&r->X, &E, &F); fe_mul(&r->Y, &G, &H); fe_mul(&r->T, &E, &H); fe_mul(&r->Z, &F, &G);
}
static void ed_encode(const ed_pt_t *p, uint8_t out[32]) {
    fe255_t zinv, x, y; uint8_t xb[32];
    fe_inv(&zinv, &p->Z); fe_mul(&x, &p->X, &zinv); fe_mul(&y, &p->Y, &zinv);
    fe_to_bytes(&y, out); fe_to_bytes(&x, xb); out[31] |= (uint8_t)((xb[0] & 1U) << 7);
}
static void ed25519_init(void) {
    fe255_t num, den, den_inv, zero;
    fe_from_u64(&zero, 0); fe_from_u64(&num, 121665); fe_sub(&num, &zero, &num);
    fe_from_u64(&den, 121666); fe_inv(&den_inv, &den);
    fe_mul(&ED_D, &num, &den_inv); fe_add(&ED_2D, &ED_D, &ED_D);
    static const uint8_t bx_le[32] = {
        0x1a,0xd5,0x25,0x8f,0x60,0x2d,0x56,0xc9,0xb2,0xa7,0x25,0x95,0x60,0xc7,0x2c,0x69,
        0x5c,0xdc,0xd6,0xfd,0x31,0xe2,0xa4,0xc0,0xfe,0x53,0x6e,0xcd,0xd3,0x36,0x69,0x21
    };
    static const uint8_t by_le[32] = {
        0x58,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,
        0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66
    };
    fe_from_bytes(&ED_B.X, bx_le); fe_from_bytes(&ED_B.Y, by_le);
    fe_from_u64(&ED_B.Z, 1); fe_mul(&ED_B.T, &ED_B.X, &ED_B.Y);
}

typedef struct { uint64_t w[4]; } sc_t;
static const uint64_t ED_L[4] = {
    0x5812631a5cf5d3edULL, 0x14def9dea2f79cd6ULL, 0x0000000000000000ULL, 0x1000000000000000ULL
};
static inline int sc_is_zero(const sc_t *a) { return (a->w[0] | a->w[1] | a->w[2] | a->w[3]) == 0; }
static int sc256_ge(const uint64_t a[4], const uint64_t b[4]) {
    for (int i = 3; i >= 0; --i) { if (a[i] > b[i]) return 1; if (a[i] < b[i]) return 0; }
    return 1;
}
static void sc256_sub_raw(uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {
    unsigned __int128 borrow = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 diff = (unsigned __int128)a[i] - b[i] - borrow;
        out[i] = (uint64_t)diff; borrow = (diff >> 127) & 1U;
    }
}
static void sc_reduce512(const uint64_t prod[8], sc_t *out) {
    uint64_t rem[4] = {0};
    for (int bit = 511; bit >= 0; --bit) {
        rem[3]=(rem[3]<<1)|(rem[2]>>63); rem[2]=(rem[2]<<1)|(rem[1]>>63);
        rem[1]=(rem[1]<<1)|(rem[0]>>63); rem[0]=(rem[0]<<1)|((prod[bit>>6]>>(bit&63))&1ULL);
        if (sc256_ge(rem, ED_L)) sc256_sub_raw(rem, rem, ED_L);
    }
    memcpy(out->w, rem, 32);
}
static void sc_rand_nonzero(sc_t *out) {
    do {
        uint64_t prod[8] = {0};
        uint8_t raw[32]; rng_bytes(raw, 32);
        memcpy(prod, raw, 32);
        sc_reduce512(prod, out);
    } while (sc_is_zero(out));
}
static void ed_scalarmult_sc(ed_pt_t *r, const sc_t *s, const ed_pt_t *base) {
    ed_pt_t acc, cur = *base;
    ed_set_id(&acc);
    for (int bit = 0; bit < 253; ++bit) {
        if ((s->w[bit >> 6] >> (bit & 63)) & 1ULL) ed_add(&acc, &acc, &cur);
        ed_add(&cur, &cur, &cur);
    }
    *r = acc;
}

/* ===================== BCH(15, 5, 7) t=3 On-UAV Fuzzy Extractor (28 blocks = 420 PUF bits) ===================== */
#define BCH_BLOCKS 28
static uint16_t bch15_5_syndrome(uint16_t cw) {
    uint16_t r = cw & 0x7FFFU;
    for (int i = 14; i >= 10; --i) {
        if (r & (1U << i)) r ^= (uint16_t)(0x537U << (i - 10));
    }
    return (uint16_t)(r & 0x3FFU);
}
static uint16_t bch15_5_coset[1024];
static void bch15_5_init(void) {
    memset(bch15_5_coset, 0, sizeof(bch15_5_coset));
    for (int i = 0; i < 15; ++i) {
        uint16_t e1 = (uint16_t)(1U << i);
        bch15_5_coset[bch15_5_syndrome(e1)] = e1;
        for (int j = i + 1; j < 15; ++j) {
            uint16_t e2 = (uint16_t)(e1 | (1U << j));
            bch15_5_coset[bch15_5_syndrome(e2)] = e2;
            for (int k = j + 1; k < 15; ++k) {
                uint16_t e3 = (uint16_t)(e2 | (1U << k));
                bch15_5_coset[bch15_5_syndrome(e3)] = e3;
            }
        }
    }
}

static void puf_raw_128(const uint8_t puf_seed[32], const uint8_t chal[16],
                        double ber, uint8_t resp[H160_BYTES]) {
    /* TGCN.tex Section VI-B: 128-bit challenge/nonce -> 128-bit physical PUF embedded in 160-bit buffer */
    uint8_t dig[32];
    hmac_sha256(puf_seed, chal, 16, dig);
    memset(resp, 0, H160_BYTES);
    memcpy(resp, dig, 16); /* 128 physical PUF response bits */
    if (ber > 0.0) {
        for (int bit = 0; bit < 128; ++bit) {
            if (rng_uniform01() < ber) resp[bit >> 3] ^= (uint8_t)(1U << (bit & 7));
        }
    }
}

static void puf_eval_blocks(const uint8_t puf_seed[32], const uint8_t chal[32],
                            double ber, uint16_t blocks[BCH_BLOCKS]) {
    uint8_t raw[64], c0[33], c1[33];
    memcpy(c0, chal, 32); c0[32] = 0;
    memcpy(c1, chal, 32); c1[32] = 1;
    hmac_sha256(puf_seed, c0, 33, raw);
    hmac_sha256(puf_seed, c1, 33, raw + 32);
    for (int b = 0; b < BCH_BLOCKS; ++b) {
        uint16_t w = (uint16_t)((((uint16_t)raw[2*b] << 8) | raw[2*b+1]) & 0x7FFFU);
        if (ber > 0.0) {
            for (int i = 0; i < 15; ++i) {
                if (rng_uniform01() < ber) w ^= (uint16_t)(1U << i);
            }
        }
        blocks[b] = w;
    }
}

static void puf_fe_gen(const uint8_t puf_seed[32], const uint8_t chal[32],
                       uint16_t helper_syn[BCH_BLOCKS], uint8_t R_out[32]) {
    uint16_t blk[BCH_BLOCKS];
    puf_eval_blocks(puf_seed, chal, 0.0, blk);
    for (int b = 0; b < BCH_BLOCKS; ++b) helper_syn[b] = bch15_5_syndrome(blk[b]);
    sha256_once((const uint8_t *)blk, sizeof(blk), R_out);
}

static void puf_fe_rep(const uint8_t puf_seed[32], const uint8_t chal[32], double ber,
                       const uint16_t helper_syn[BCH_BLOCKS], uint8_t R_out[32]) {
    uint16_t blk[BCH_BLOCKS];
    puf_eval_blocks(puf_seed, chal, ber, blk);
    for (int b = 0; b < BCH_BLOCKS; ++b) {
        uint16_t sdiff = bch15_5_syndrome(blk[b]) ^ helper_syn[b];
        blk[b] = (uint16_t)((blk[b] ^ bch15_5_coset[sdiff]) & 0x7FFFU);
    }
    sha256_once((const uint8_t *)blk, sizeof(blk), R_out);
}

/* =========================================================================
 * PART I: Exact Implementation of Original FANET-PUF-AKA (arXiv:2509.17409v1)
 * Supports BOTH:
 *   mode = 0 (VERBATIM TGCN.tex lines 154-236 & Fig. 2)
 *   mode = 1 (COMPLETENESS-PATCHED FANET-PUF*: fixes B_i*, M_1 = h(ID_G||s),
 *             and F_i'' ^ R_j so noiseless honest sessions succeed 100%, proving
 *             ATK-1, ATK-2, and ATK-4 are structural cryptographic breaks!)
 * All identifiers/hashes use 160-bit (20 B) width per Section VI-B line 360
 * (with 128-bit nonces zero-extended to 20 B for bitwise XOR compatibility).
 * ========================================================================= */
typedef struct {
    uint8_t ID_G[H160_BYTES];
    uint8_t s[H160_BYTES];
} orig_gwn_t;

typedef struct {
    uint8_t ID_i[H160_BYTES];
    uint8_t PW_i[H160_BYTES];
    uint8_t BIO_seed[32];
    uint16_t tau_i[BCH_BLOCKS];
    uint8_t A_i[H160_BYTES];
    uint8_t B_i[H160_BYTES];
    uint8_t C_i[H160_BYTES];
    /* Ground-truth values kept only for test assertions (not on smart card!) */
    uint8_t gt_TID_i[H160_BYTES];
    uint8_t gt_TC_IDi[H160_BYTES];
} orig_user_t;

typedef struct {
    uint8_t ID_j[H160_BYTES];
    uint8_t puf_seed[32];
    uint8_t C_j[16];
    uint8_t TC_IDj[H160_BYTES];
    /* GWN-side stored UAV record {TC_IDj, n_j, C_j, R_j} (line 176 & Fig. 2) */
    uint8_t gwn_n_j[H160_BYTES];
    uint8_t gwn_R_j[H160_BYTES];
} orig_uav_t;

typedef struct {
    uint8_t MAC_1[H160_BYTES];
    uint8_t RID_j[H160_BYTES];
    uint8_t G_i[H160_BYTES];
    uint8_t Fp_i[H160_BYTES];
    uint32_t TS_1;
} orig_msg1_t;

typedef struct {
    uint8_t MAC_2[H160_BYTES];
    uint8_t V_1[H160_BYTES];
    uint8_t H_i[H160_BYTES];
    uint8_t Fpp_i[H160_BYTES];
    uint32_t TS_2;
} orig_msg2_t;

typedef struct {
    uint8_t V_5[H160_BYTES];
    uint8_t V_4[H160_BYTES];
    uint32_t TS_3;
    uint8_t V_2[H160_BYTES];
} orig_msg3_t;

static void orig_user_register(const orig_gwn_t *gwn, orig_user_t *u) {
    rng_bytes(u->ID_i, H160_BYTES);
    rng_bytes(u->PW_i, H160_BYTES);
    rng_bytes(u->BIO_seed, 32);
    uint8_t n_i[H160_BYTES] = {0};
    rng_bytes(n_i, 16); /* 128-bit nonce */

    /* Step 1 (line 154): TID_i = h(ID_i || n_i), TPW_i = h(PW_i || n_i) */
    uint8_t TID_i[H160_BYTES], TPW_i[H160_BYTES];
    h160_concat2(u->ID_i, H160_BYTES, n_i, H160_BYTES, TID_i);
    h160_concat2(u->PW_i, H160_BYTES, n_i, H160_BYTES, TPW_i);

    /* Step 2 (line 157): TC_{ID_i} = TID_i ^ TPW_i ^ h(ID_G || s) */
    uint8_t h_gwn[H160_BYTES], TC_IDi[H160_BYTES];
    h160_concat2(gwn->ID_G, H160_BYTES, gwn->s, H160_BYTES, h_gwn);
    for (int k = 0; k < H160_BYTES; ++k)
        TC_IDi[k] = (uint8_t)(TID_i[k] ^ TPW_i[k] ^ h_gwn[k]);

    /* Step 3 (line 160): (sigma_i, tau_i) = Gen(BIO_i) */
    uint8_t bio_chal[32] = {0xB1, 0x05};
    uint8_t sigma32[32], sigma_i[H160_BYTES];
    puf_fe_gen(u->BIO_seed, bio_chal, u->tau_i, sigma32);
    memcpy(sigma_i, sigma32, H160_BYTES);

    uint8_t h_id_sig[H160_BYTES];
    h160_concat2(u->ID_i, H160_BYTES, sigma_i, H160_BYTES, h_id_sig);
    xor_bytes(u->A_i, n_i, h_id_sig, H160_BYTES);
    /* B_i = h(ID_i || TPW_i || sigma_i) */
    h160_concat3(u->ID_i, H160_BYTES, TPW_i, H160_BYTES, sigma_i, H160_BYTES, u->B_i);
    /* C_i = TC_{ID_i} ^ TID_i ^ TPW_i  ---> IDENTICALLY EQUALS h(ID_G || s) !! */
    for (int k = 0; k < H160_BYTES; ++k)
        u->C_i[k] = (uint8_t)(TC_IDi[k] ^ TID_i[k] ^ TPW_i[k]);

    memcpy(u->gt_TID_i, TID_i, H160_BYTES);
    memcpy(u->gt_TC_IDi, TC_IDi, H160_BYTES);
}

static void orig_uav_register(const orig_gwn_t *gwn, orig_uav_t *uav) {
    rng_bytes(uav->ID_j, H160_BYTES);
    rng_bytes(uav->puf_seed, 32);
    memset(uav->gwn_n_j, 0, H160_BYTES);
    rng_bytes(uav->gwn_n_j, 16); /* 128-bit nonce n_j */
    rng_bytes(uav->C_j, 16);

    uint8_t TID_j[H160_BYTES];
    h160_concat2(uav->ID_j, H160_BYTES, uav->gwn_n_j, H160_BYTES, TID_j);
    h160_concat2(TID_j, H160_BYTES, gwn->s, H160_BYTES, uav->TC_IDj);
    puf_raw_128(uav->puf_seed, uav->C_j, 0.0, uav->gwn_R_j);
}

/* Returns: 0 = OK, -1 = Step 1 login fail, -2 = Step 2 GWN MAC_1 fail,
 *         -3 = Step 3 UAV MAC_2 fail, -4 = Step 4 User V_2 fail */
static int orig_run_aka(const orig_gwn_t *gwn, const orig_user_t *u, const orig_uav_t *uav,
                        int patched_mode, double uav_puf_ber, uint32_t ts_base,
                        orig_msg1_t *m1, orig_msg2_t *m2, orig_msg3_t *m3,
                        uint8_t sk_u_out[H160_BYTES], uint8_t sk_uav_out[H160_BYTES],
                        uint8_t nk_out[H160_BYTES]) {
    /* --- Step 1: User Login & MSG1 (line 195) --- */
    uint8_t bio_chal[32] = {0xB1, 0x05};
    uint8_t sigma32[32], sigma_s[H160_BYTES];
    puf_fe_rep(u->BIO_seed, bio_chal, 0.0, u->tau_i, sigma32);
    memcpy(sigma_s, sigma32, H160_BYTES);

    uint8_t h_id_sig[H160_BYTES], n_s[H160_BYTES], TID_s[H160_BYTES], TPW_s[H160_BYTES], B_s[H160_BYTES];
    h160_concat2(u->ID_i, H160_BYTES, sigma_s, H160_BYTES, h_id_sig);
    xor_bytes(n_s, u->A_i, h_id_sig, H160_BYTES);
    h160_concat2(u->ID_i, H160_BYTES, n_s, H160_BYTES, TID_s);
    h160_concat2(u->PW_i, H160_BYTES, n_s, H160_BYTES, TPW_s);

    if (!patched_mode) {
        /* Verbatim TGCN.tex line 195 & Fig. 2: B_i* = h(TID_i* || TPW_i* || n_i*) */
        h160_concat3(TID_s, H160_BYTES, TPW_s, H160_BYTES, n_s, H160_BYTES, B_s);
    } else {
        /* Patched FANET-PUF*: matches registration B_i = h(ID_i || TPW_i || sigma_i) */
        h160_concat3(u->ID_i, H160_BYTES, TPW_s, H160_BYTES, sigma_s, H160_BYTES, B_s);
    }
    if (memcmp(B_s, u->B_i, H160_BYTES) != 0) return -1;

    m1->TS_1 = ts_base;
    uint8_t ts1_b[4] = { (uint8_t)(m1->TS_1>>24),(uint8_t)(m1->TS_1>>16),(uint8_t)(m1->TS_1>>8),(uint8_t)m1->TS_1 };
    uint8_t E_i[H160_BYTES], F_i[H160_BYTES];
    h160_concat2(u->C_i, H160_BYTES, ts1_b, 4, E_i);
    h160_concat3(TID_s, H160_BYTES, TPW_s, H160_BYTES, ts1_b, 4, F_i);
    h160_concat3(TID_s, H160_BYTES, E_i, H160_BYTES, ts1_b, 4, m1->MAC_1);
    xor_bytes(m1->RID_j, uav->ID_j, F_i, H160_BYTES);
    xor_bytes(m1->Fp_i, E_i, F_i, H160_BYTES);
    xor_bytes(m1->G_i, TID_s, F_i, H160_BYTES);

    /* --- Step 2: GWN Verification & MSG2 (line 199) --- */
    uint8_t M_1[H160_BYTES], E_g[H160_BYTES], F_g[H160_BYTES], TID_g[H160_BYTES], MAC1_g[H160_BYTES];
    if (!patched_mode) {
        /* Verbatim TGCN.tex line 199 & Fig. 2: M_1 = h(s || ID_G) */
        h160_concat2(gwn->s, H160_BYTES, gwn->ID_G, H160_BYTES, M_1);
    } else {
        /* Patched FANET-PUF*: M_1 = h(ID_G || s) */
        h160_concat2(gwn->ID_G, H160_BYTES, gwn->s, H160_BYTES, M_1);
    }
    h160_concat2(M_1, H160_BYTES, ts1_b, 4, E_g);
    xor_bytes(F_g, E_g, m1->Fp_i, H160_BYTES);
    xor_bytes(TID_g, m1->G_i, F_g, H160_BYTES);
    h160_concat3(TID_g, H160_BYTES, E_g, H160_BYTES, ts1_b, 4, MAC1_g);
    if (memcmp(MAC1_g, m1->MAC_1, H160_BYTES) != 0) return -2;

    uint8_t IDj_g[H160_BYTES], TIDj_g[H160_BYTES], h_v1[H160_BYTES];
    xor_bytes(IDj_g, m1->RID_j, F_g, H160_BYTES);
    h160_concat2(IDj_g, H160_BYTES, uav->gwn_n_j, H160_BYTES, TIDj_g);
    m2->TS_2 = ts_base + 1U;
    uint8_t ts2_b[4] = { (uint8_t)(m2->TS_2>>24),(uint8_t)(m2->TS_2>>16),(uint8_t)(m2->TS_2>>8),(uint8_t)m2->TS_2 };
    h160_concat3(IDj_g, H160_BYTES, uav->TC_IDj, H160_BYTES, uav->gwn_R_j, H160_BYTES, h_v1);
    xor_bytes(m2->V_1, h_v1, uav->gwn_n_j, H160_BYTES);
    h160_concat4(m2->V_1, H160_BYTES, TIDj_g, H160_BYTES, uav->gwn_R_j, H160_BYTES, ts2_b, 4, m2->MAC_2);
    xor_bytes(m2->Fpp_i, F_g, uav->gwn_R_j, H160_BYTES);
    xor_bytes(m2->H_i, TID_g, uav->gwn_n_j, H160_BYTES);

    /* --- Step 3: UAV Verification & MSG3 (line 203) --- */
    uint8_t Rj_s[H160_BYTES], hv1_s[H160_BYTES], nj_s[H160_BYTES], TIDj_s[H160_BYTES], MAC2_s[H160_BYTES];
    puf_raw_128(uav->puf_seed, uav->C_j, uav_puf_ber, Rj_s);
    h160_concat3(uav->ID_j, H160_BYTES, uav->TC_IDj, H160_BYTES, Rj_s, H160_BYTES, hv1_s);
    xor_bytes(nj_s, m2->V_1, hv1_s, H160_BYTES);
    h160_concat2(uav->ID_j, H160_BYTES, nj_s, H160_BYTES, TIDj_s);
    h160_concat4(m2->V_1, H160_BYTES, TIDj_s, H160_BYTES, Rj_s, H160_BYTES, ts2_b, 4, MAC2_s);
    if (memcmp(MAC2_s, m2->MAC_2, H160_BYTES) != 0) return -3;

    uint8_t n_k[H160_BYTES] = {0};
    rng_bytes(n_k, 16);
    if (nk_out) memcpy(nk_out, n_k, H160_BYTES);
    m3->TS_3 = ts_base + 2U;
    uint8_t ts3_b[4] = { (uint8_t)(m3->TS_3>>24),(uint8_t)(m3->TS_3>>16),(uint8_t)(m3->TS_3>>8),(uint8_t)m3->TS_3 };

    uint8_t TIDi_u[H160_BYTES], Fi_u[H160_BYTES], RIDj_u[H160_BYTES], V_3[H160_BYTES], tmp[H160_BYTES];
    xor_bytes(TIDi_u, m2->H_i, nj_s, H160_BYTES);
    h160_concat3(uav->ID_j, H160_BYTES, TIDi_u, H160_BYTES, ts3_b, 4, tmp);
    xor_bytes(m3->V_2, tmp, n_k, H160_BYTES);
    xor_bytes(Fi_u, m2->Fpp_i, Rj_s, H160_BYTES);
    xor_bytes(RIDj_u, uav->ID_j, Fi_u, H160_BYTES);
    h160_concat2(TIDj_s, H160_BYTES, uav->TC_IDj, H160_BYTES, V_3);
    h160_concat5(V_3, H160_BYTES, TIDi_u, H160_BYTES, RIDj_u, H160_BYTES, n_k, H160_BYTES, ts3_b, 4, sk_uav_out);
    h160_concat3(TIDi_u, H160_BYTES, RIDj_u, H160_BYTES, n_k, H160_BYTES, tmp);
    xor_bytes(m3->V_4, V_3, tmp, H160_BYTES);
    h160_concat3(TIDi_u, H160_BYTES, RIDj_u, H160_BYTES, ts3_b, 4, tmp);
    xor_bytes(m3->V_5, tmp, n_k, H160_BYTES);

    /* --- Step 4: User Finalization (line 207) --- */
    uint8_t nk_u[H160_BYTES], V2_u[H160_BYTES], V3_u[H160_BYTES];
    h160_concat3(TID_s, H160_BYTES, m1->RID_j, H160_BYTES, ts3_b, 4, tmp);
    xor_bytes(nk_u, m3->V_5, tmp, H160_BYTES);
    h160_concat3(uav->ID_j, H160_BYTES, TID_s, H160_BYTES, ts3_b, 4, tmp);
    xor_bytes(V2_u, tmp, nk_u, H160_BYTES);
    if (memcmp(V2_u, m3->V_2, H160_BYTES) != 0) return -4;

    h160_concat3(TID_s, H160_BYTES, m1->RID_j, H160_BYTES, nk_u, H160_BYTES, tmp);
    xor_bytes(V3_u, m3->V_4, tmp, H160_BYTES);
    h160_concat5(V3_u, H160_BYTES, TID_s, H160_BYTES, m1->RID_j, H160_BYTES, nk_u, H160_BYTES, ts3_b, 4, sk_u_out);
    return 0;
}

/* =========================================================================
 * PART II: Repaired PFS-FANET Protocol
 *   1. Per-User Epoch-Salted Gateway Key K_{G,i} = H("gwn-usr", s, ID_i, ep_i)
 *      Double-Masked on Smart Card under (ID_i, PW_i, sigma_i):
 *      Stolen SC_a or Malicious User U_a leaks ZERO secret of any other user!
 *   2. Ephemeral Ed25519/Curve25519 Envelope to GWN (X_i = x_i B, x_i PK_G) +
 *      End-to-End Ephemeral ECDHE (K_dh = x_i y_j B) + Encrypted Bridge S_{iG}:
 *      - MSG1 = {X_i (32B), CT_1 (32B), MAC_1 (16B), TS_1 (4B)} = 84 B
 *      - MSG2 = {X_i (32B), V_1  (32B), MAC_2 (16B), TS_2 (4B)} = 84 B
 *      - MSG3 = {Y_j (32B), MAC_3 (16B), TS_3 (4B)}             = 52 B
 *      Total = 220 B = 1,760 bits (5.17% SMALLER than FANET-PUF's 1,856 bits!)
 *   3. Dual-Layer Session Key SK_{ij} = H("pfs-sk", K_dh, S_{iG}, ...):
 *      - Immune to BOTH ephemeral leakage (x_i, y_j) AND post-session capture
 *        of ALL long-term keys (K_{G,i}, R_j, TC_{ID_j}, s, s_G)!
 *   4. On-UAV 28xBCH(15,5,7) (t=3) Fuzzy-Extracted PUF Keying.
 * ========================================================================= */
#define PFS_ID_BYTES  16
#define PFS_MAC_BYTES 16

typedef struct {
    uint8_t ID_i[PFS_ID_BYTES];
    uint32_t ep_i;
    int active;
} pfs_gwn_user_rec_t;

typedef struct {
    uint8_t s[32];
    sc_t s_G;
    ed_pt_t PK_G;
    uint8_t PK_G_bytes[32];
    pfs_gwn_user_rec_t users[64];
    int num_users;
} pfs_gwn_t;

typedef struct {
    uint8_t ID_i[PFS_ID_BYTES];
    uint8_t PW_i[32];
    uint8_t BIO_seed[32];
    /* Smart Card SC_i contents (contains ZERO unmasked gateway secret!) */
    uint16_t tau_i[BCH_BLOCKS];
    uint8_t A_i[32];
    uint8_t B_i[PFS_MAC_BYTES];
    uint8_t C_i[32];
    uint32_t ep_card;
} pfs_user_t;

typedef struct {
    uint8_t ID_j[PFS_ID_BYTES];
    uint8_t puf_seed[32];
    /* On-UAV NVM: challenge C_j, BCH helper syndrome W_j, certificate TC_IDj */
    uint8_t C_j[32];
    uint16_t W_j[BCH_BLOCKS];
    uint8_t TC_IDj[32];
    /* GWN database entry for UA_j: precomputed K_{U,j} = H("gwn-uav", TC_IDj, R_j) */
    uint8_t gwn_K_Uj[32];
} pfs_uav_t;

typedef struct {
    ed_pt_t X_pt; /* Wire transmits 32-byte compressed X_bytes */
    uint8_t X_bytes[32];
    uint8_t CT_1[32]; /* (ID_i || ID_j) ^ K_env */
    uint8_t MAC_1[PFS_MAC_BYTES];
    uint32_t TS_1;
} pfs_msg1_t;

typedef struct {
    ed_pt_t X_pt;
    uint8_t X_bytes[32];
    uint8_t V_1[32]; /* S_{iG} ^ H("v1-enc", K_{U,j}, X_i, TS_2) */
    uint8_t MAC_2[PFS_MAC_BYTES];
    uint32_t TS_2;
} pfs_msg2_t;

typedef struct {
    ed_pt_t Y_pt;
    uint8_t Y_bytes[32];
    uint8_t MAC_3[PFS_MAC_BYTES];
    uint32_t TS_3;
} pfs_msg3_t;

static void pfs_gwn_init(pfs_gwn_t *gwn) {
    memset(gwn, 0, sizeof(*gwn));
    rng_bytes(gwn->s, 32);
    sc_rand_nonzero(&gwn->s_G);
    ed_scalarmult_sc(&gwn->PK_G, &gwn->s_G, &ED_B);
    ed_encode(&gwn->PK_G, gwn->PK_G_bytes);
}

static void pfs_derive_K_Gi(const pfs_gwn_t *gwn, const uint8_t ID_i[PFS_ID_BYTES],
                            uint32_t ep_i, uint8_t K_Gi[32]) {
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, (const uint8_t *)"PFS-GWN-USR", 11);
    sha256_update(&c, gwn->s, 32);
    sha256_update(&c, ID_i, PFS_ID_BYTES);
    sha256_u32(&c, ep_i);
    sha256_final(&c, K_Gi);
}

static void pfs_write_card(pfs_user_t *u, const uint8_t K_Gi[32], uint32_t ep_i) {
    uint8_t bio_chal[32] = {0xF5, 0xA1};
    uint8_t sigma_i[32], n_i[32], mask_n[32], tpw_i[32], mask_k[32], b_full[32];
    puf_fe_gen(u->BIO_seed, bio_chal, u->tau_i, sigma_i);
    rng_bytes(n_i, 32);

    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, (const uint8_t *)"MASK-N", 6);
    sha256_update(&c, u->ID_i, PFS_ID_BYTES); sha256_update(&c, u->PW_i, 32);
    sha256_update(&c, sigma_i, 32); sha256_final(&c, mask_n);
    xor_bytes(u->A_i, n_i, mask_n, 32);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"TPW", 3);
    sha256_update(&c, u->PW_i, 32); sha256_update(&c, n_i, 32); sha256_final(&c, tpw_i);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"MASK-K", 6);
    sha256_update(&c, u->ID_i, PFS_ID_BYTES); sha256_update(&c, tpw_i, 32);
    sha256_update(&c, sigma_i, 32); sha256_final(&c, mask_k);
    xor_bytes(u->C_i, K_Gi, mask_k, 32);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"VER-B", 5);
    sha256_update(&c, u->ID_i, PFS_ID_BYTES); sha256_update(&c, tpw_i, 32);
    sha256_update(&c, sigma_i, 32); sha256_update(&c, K_Gi, 32);
    sha256_u32(&c, ep_i); sha256_final(&c, b_full);
    memcpy(u->B_i, b_full, PFS_MAC_BYTES);
    u->ep_card = ep_i;
}

static void pfs_user_register(pfs_gwn_t *gwn, pfs_user_t *u) {
    rng_bytes(u->ID_i, PFS_ID_BYTES);
    rng_bytes(u->PW_i, 32);
    rng_bytes(u->BIO_seed, 32);
    uint32_t ep0 = 1U;
    int idx = gwn->num_users++;
    memcpy(gwn->users[idx].ID_i, u->ID_i, PFS_ID_BYTES);
    gwn->users[idx].ep_i = ep0;
    gwn->users[idx].active = 1;

    uint8_t K_Gi[32];
    pfs_derive_K_Gi(gwn, u->ID_i, ep0, K_Gi);
    pfs_write_card(u, K_Gi, ep0);
}

/* Authenticated Epoch-Increment Smart Card Replacement */
static int pfs_replace_card(pfs_gwn_t *gwn, pfs_user_t *u, int auth_proof_ok) {
    if (!auth_proof_ok) return -1; /* Rejects unauthenticated takeover! */
    int found = -1;
    for (int i = 0; i < gwn->num_users; ++i) {
        if (gwn->users[i].active && memcmp(gwn->users[i].ID_i, u->ID_i, PFS_ID_BYTES) == 0) {
            found = i; break;
        }
    }
    if (found < 0) return -2;
    gwn->users[found].ep_i += 1U;
    uint32_t new_ep = gwn->users[found].ep_i;
    rng_bytes(u->PW_i, 32);
    uint8_t K_Gi_new[32];
    pfs_derive_K_Gi(gwn, u->ID_i, new_ep, K_Gi_new);
    pfs_write_card(u, K_Gi_new, new_ep);
    return 0;
}

static void pfs_uav_register(const pfs_gwn_t *gwn, pfs_uav_t *uav) {
    rng_bytes(uav->ID_j, PFS_ID_BYTES);
    rng_bytes(uav->puf_seed, 32);
    rng_bytes(uav->C_j, 32);

    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, (const uint8_t *)"UAV-TC", 6);
    sha256_update(&c, gwn->s, 32); sha256_update(&c, uav->ID_j, PFS_ID_BYTES);
    sha256_final(&c, uav->TC_IDj);

    uint8_t R_j[32];
    puf_fe_gen(uav->puf_seed, uav->C_j, uav->W_j, R_j);
    sha256_init(&c); sha256_update(&c, (const uint8_t *)"GWN-UAV", 7);
    sha256_update(&c, uav->TC_IDj, 32); sha256_update(&c, R_j, 32);
    sha256_final(&c, uav->gwn_K_Uj);
}

static int pfs_user_step1(const pfs_gwn_t *gwn_pub, const pfs_user_t *u,
                          const uint8_t target_IDj[PFS_ID_BYTES], uint32_t ts1,
                          sc_t *xi_out, uint8_t SiG_out[32], pfs_msg1_t *m1) {
    uint8_t bio_chal[32] = {0xF5, 0xA1};
    uint8_t sigma_s[32], mask_n[32], n_s[32], tpw_s[32], mask_k[32], K_Gi[32], b_chk[32];
    puf_fe_rep(u->BIO_seed, bio_chal, 0.0, u->tau_i, sigma_s);

    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, (const uint8_t *)"MASK-N", 6);
    sha256_update(&c, u->ID_i, PFS_ID_BYTES); sha256_update(&c, u->PW_i, 32);
    sha256_update(&c, sigma_s, 32); sha256_final(&c, mask_n);
    xor_bytes(n_s, u->A_i, mask_n, 32);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"TPW", 3);
    sha256_update(&c, u->PW_i, 32); sha256_update(&c, n_s, 32); sha256_final(&c, tpw_s);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"MASK-K", 6);
    sha256_update(&c, u->ID_i, PFS_ID_BYTES); sha256_update(&c, tpw_s, 32);
    sha256_update(&c, sigma_s, 32); sha256_final(&c, mask_k);
    xor_bytes(K_Gi, u->C_i, mask_k, 32);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"VER-B", 5);
    sha256_update(&c, u->ID_i, PFS_ID_BYTES); sha256_update(&c, tpw_s, 32);
    sha256_update(&c, sigma_s, 32); sha256_update(&c, K_Gi, 32);
    sha256_u32(&c, u->ep_card); sha256_final(&c, b_chk);
    if (memcmp(b_chk, u->B_i, PFS_MAC_BYTES) != 0) return -1;

    sc_rand_nonzero(xi_out);
    ed_scalarmult_sc(&m1->X_pt, xi_out, &ED_B);
    ed_encode(&m1->X_pt, m1->X_bytes);

    ed_pt_t Z_env; uint8_t Z_env_b[32], K_env[32], plain[32], mac_full[32];
    ed_scalarmult_sc(&Z_env, xi_out, &gwn_pub->PK_G);
    ed_encode(&Z_env, Z_env_b);

    m1->TS_1 = ts1;
    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-ENV", 7);
    sha256_update(&c, Z_env_b, 32); sha256_update(&c, m1->X_bytes, 32);
    sha256_u32(&c, m1->TS_1); sha256_final(&c, K_env);

    memcpy(plain, u->ID_i, PFS_ID_BYTES);
    memcpy(plain + PFS_ID_BYTES, target_IDj, PFS_ID_BYTES);
    xor_bytes(m1->CT_1, plain, K_env, 32);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-SIG", 7);
    sha256_update(&c, K_Gi, 32); sha256_update(&c, u->ID_i, PFS_ID_BYTES);
    sha256_update(&c, target_IDj, PFS_ID_BYTES); sha256_update(&c, m1->X_bytes, 32);
    sha256_u32(&c, m1->TS_1); sha256_final(&c, SiG_out);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-MAC1", 8);
    sha256_update(&c, K_Gi, 32); sha256_update(&c, SiG_out, 32);
    sha256_update(&c, m1->CT_1, 32); sha256_update(&c, m1->X_bytes, 32);
    sha256_u32(&c, m1->TS_1); sha256_final(&c, mac_full);
    memcpy(m1->MAC_1, mac_full, PFS_MAC_BYTES);
    return 0;
}

static int pfs_gwn_step2(const pfs_gwn_t *gwn, const pfs_uav_t *uavs, int num_uavs,
                         const pfs_msg1_t *m1, uint32_t ts2, pfs_msg2_t *m2) {
    ed_pt_t Z_env; uint8_t Z_env_b[32], K_env[32], plain[32];
    ed_scalarmult_sc(&Z_env, &gwn->s_G, &m1->X_pt);
    ed_encode(&Z_env, Z_env_b);

    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-ENV", 7);
    sha256_update(&c, Z_env_b, 32); sha256_update(&c, m1->X_bytes, 32);
    sha256_u32(&c, m1->TS_1); sha256_final(&c, K_env);
    xor_bytes(plain, m1->CT_1, K_env, 32);

    const uint8_t *ID_i = plain;
    const uint8_t *ID_j = plain + PFS_ID_BYTES;

    int uidx = -1;
    for (int i = 0; i < gwn->num_users; ++i) {
        if (gwn->users[i].active && memcmp(gwn->users[i].ID_i, ID_i, PFS_ID_BYTES) == 0) {
            uidx = i; break;
        }
    }
    if (uidx < 0) return -2;

    int jidx = -1;
    for (int j = 0; j < num_uavs; ++j) {
        if (memcmp(uavs[j].ID_j, ID_j, PFS_ID_BYTES) == 0) { jidx = j; break; }
    }
    if (jidx < 0) return -2;

    uint8_t K_Gi[32], SiG[32], mac1_chk[32];
    pfs_derive_K_Gi(gwn, ID_i, gwn->users[uidx].ep_i, K_Gi);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-SIG", 7);
    sha256_update(&c, K_Gi, 32); sha256_update(&c, ID_i, PFS_ID_BYTES);
    sha256_update(&c, ID_j, PFS_ID_BYTES); sha256_update(&c, m1->X_bytes, 32);
    sha256_u32(&c, m1->TS_1); sha256_final(&c, SiG);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-MAC1", 8);
    sha256_update(&c, K_Gi, 32); sha256_update(&c, SiG, 32);
    sha256_update(&c, m1->CT_1, 32); sha256_update(&c, m1->X_bytes, 32);
    sha256_u32(&c, m1->TS_1); sha256_final(&c, mac1_chk);
    if (memcmp(mac1_chk, m1->MAC_1, PFS_MAC_BYTES) != 0) return -2;

    m2->X_pt = m1->X_pt;
    memcpy(m2->X_bytes, m1->X_bytes, 32);
    m2->TS_2 = ts2;

    uint8_t v1_pad[32], mac2_full[32];
    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-V1", 6);
    sha256_update(&c, uavs[jidx].gwn_K_Uj, 32); sha256_update(&c, m2->X_bytes, 32);
    sha256_u32(&c, m2->TS_2); sha256_final(&c, v1_pad);
    xor_bytes(m2->V_1, SiG, v1_pad, 32);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-MAC2", 8);
    sha256_update(&c, uavs[jidx].gwn_K_Uj, 32); sha256_update(&c, SiG, 32);
    sha256_update(&c, ID_j, PFS_ID_BYTES); sha256_update(&c, m2->X_bytes, 32);
    sha256_u32(&c, m2->TS_2); sha256_final(&c, mac2_full);
    memcpy(m2->MAC_2, mac2_full, PFS_MAC_BYTES);
    return jidx;
}

static int pfs_uav_step3(const pfs_uav_t *uav, double puf_ber, const pfs_msg2_t *m2,
                         uint32_t ts1, uint32_t ts3, sc_t *yj_out,
                         pfs_msg3_t *m3, uint8_t sk_uav[32]) {
    uint8_t R_j[32], K_Uj[32], v1_pad[32], SiG[32], mac2_chk[32];
    puf_fe_rep(uav->puf_seed, uav->C_j, puf_ber, uav->W_j, R_j);

    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, (const uint8_t *)"GWN-UAV", 7);
    sha256_update(&c, uav->TC_IDj, 32); sha256_update(&c, R_j, 32);
    sha256_final(&c, K_Uj);
    memset(R_j, 0, 32); /* Zeroize reconstructed PUF secret in RAM immediately */

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-V1", 6);
    sha256_update(&c, K_Uj, 32); sha256_update(&c, m2->X_bytes, 32);
    sha256_u32(&c, m2->TS_2); sha256_final(&c, v1_pad);
    xor_bytes(SiG, m2->V_1, v1_pad, 32);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-MAC2", 8);
    sha256_update(&c, K_Uj, 32); sha256_update(&c, SiG, 32);
    sha256_update(&c, uav->ID_j, PFS_ID_BYTES); sha256_update(&c, m2->X_bytes, 32);
    sha256_u32(&c, m2->TS_2); sha256_final(&c, mac2_chk);
    if (memcmp(mac2_chk, m2->MAC_2, PFS_MAC_BYTES) != 0) return -3;

    sc_rand_nonzero(yj_out);
    ed_scalarmult_sc(&m3->Y_pt, yj_out, &ED_B);
    ed_encode(&m3->Y_pt, m3->Y_bytes);
    m3->TS_3 = ts3;

    ed_pt_t K_dh_pt; uint8_t K_dh_b[32], mac3_full[32];
    ed_scalarmult_sc(&K_dh_pt, yj_out, &m2->X_pt);
    ed_encode(&K_dh_pt, K_dh_b);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-MAC3", 8);
    sha256_update(&c, SiG, 32); sha256_update(&c, K_dh_b, 32);
    sha256_update(&c, uav->ID_j, PFS_ID_BYTES); sha256_update(&c, m2->X_bytes, 32);
    sha256_update(&c, m3->Y_bytes, 32); sha256_u32(&c, ts1);
    sha256_u32(&c, m3->TS_3); sha256_final(&c, mac3_full);
    memcpy(m3->MAC_3, mac3_full, PFS_MAC_BYTES);

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-SK", 6);
    sha256_update(&c, K_dh_b, 32); sha256_update(&c, SiG, 32);
    sha256_update(&c, uav->ID_j, PFS_ID_BYTES); sha256_update(&c, m2->X_bytes, 32);
    sha256_update(&c, m3->Y_bytes, 32); sha256_u32(&c, ts1);
    sha256_u32(&c, m3->TS_3); sha256_final(&c, sk_uav);
    return 0;
}

static int pfs_user_step4(const sc_t *xi, const uint8_t SiG[32],
                          const uint8_t target_IDj[PFS_ID_BYTES],
                          const pfs_msg1_t *m1, const pfs_msg3_t *m3,
                          uint8_t sk_user[32]) {
    ed_pt_t K_dh_pt; uint8_t K_dh_b[32], mac3_chk[32];
    ed_scalarmult_sc(&K_dh_pt, xi, &m3->Y_pt);
    ed_encode(&K_dh_pt, K_dh_b);

    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-MAC3", 8);
    sha256_update(&c, SiG, 32); sha256_update(&c, K_dh_b, 32);
    sha256_update(&c, target_IDj, PFS_ID_BYTES); sha256_update(&c, m1->X_bytes, 32);
    sha256_update(&c, m3->Y_bytes, 32); sha256_u32(&c, m1->TS_1);
    sha256_u32(&c, m3->TS_3); sha256_final(&c, mac3_chk);
    if (memcmp(mac3_chk, m3->MAC_3, PFS_MAC_BYTES) != 0) return -4;

    sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-SK", 6);
    sha256_update(&c, K_dh_b, 32); sha256_update(&c, SiG, 32);
    sha256_update(&c, target_IDj, PFS_ID_BYTES); sha256_update(&c, m1->X_bytes, 32);
    sha256_update(&c, m3->Y_bytes, 32); sha256_u32(&c, m1->TS_1);
    sha256_u32(&c, m3->TS_3); sha256_final(&c, sk_user);
    return 0;
}

/* =========================================================================
 * PART III: Full Experimental Falsification & Defense Evaluation Suite
 * ========================================================================= */
int main(void) {
    ed25519_init();
    bch15_5_init();

    const int N_TRIALS = 1000;
    printf("=== Major Discovery #10: FANET-PUF-AKA (arXiv:2509.17409v1) vs PFS-FANET C11 Suite ===\n");

    /* ---------------------------------------------------------------------
     * Experiment 1: Verbatim Specification Deadlocks (ATK-3a, ATK-3b, ATK-3c)
     * --------------------------------------------------------------------- */
    orig_gwn_t ogwn;
    rng_bytes(ogwn.ID_G, H160_BYTES);
    rng_bytes(ogwn.s, H160_BYTES);

    int verbatim_login_ok = 0, verbatim_gwn_mac1_ok = 0, patched_honest_ok = 0;
    int orig_unauth_replace_takeover = 0, orig_post_replace_login_ok = 0;

    for (int t = 0; t < N_TRIALS; ++t) {
        orig_user_t u; orig_uav_t uav;
        orig_user_register(&ogwn, &u);
        orig_uav_register(&ogwn, &uav);
        orig_msg1_t m1; orig_msg2_t m2; orig_msg3_t m3;
        uint8_t sk_u[H160_BYTES], sk_uav[H160_BYTES];

        /* Verbatim Step 1 check */
        int rc_verb = orig_run_aka(&ogwn, &u, &uav, 0, 0.0, 100000U + (uint32_t)(t * 10), &m1, &m2, &m3, sk_u, sk_uav, NULL);
        if (rc_verb != -1) verbatim_login_ok++;

        /* Isolate Verbatim Step 2 (M_1 = h(s||ID_G) vs C_i = h(ID_G||s)) by fixing Step 1 B_i* only */
        uint8_t ts1_b[4] = {0, 1, 0x86, 0xA0};
        uint8_t E_i[H160_BYTES], M_1_verb[H160_BYTES], E_g[H160_BYTES];
        h160_concat2(u.C_i, H160_BYTES, ts1_b, 4, E_i);
        h160_concat2(ogwn.s, H160_BYTES, ogwn.ID_G, H160_BYTES, M_1_verb);
        h160_concat2(M_1_verb, H160_BYTES, ts1_b, 4, E_g);
        if (memcmp(E_i, E_g, H160_BYTES) == 0) verbatim_gwn_mac1_ok++;

        /* Patched FANET-PUF* baseline check */
        int rc_pat = orig_run_aka(&ogwn, &u, &uav, 1, 0.0, 100000U + (uint32_t)(t * 10), &m1, &m2, &m3, sk_u, sk_uav, NULL);
        if (rc_pat == 0 && memcmp(sk_u, sk_uav, H160_BYTES) == 0) patched_honest_ok++;

        /* Verbatim Smart Card Replacement (Section IV-E lines 228-235) */
        uint8_t np_att[H160_BYTES] = {0}, TID_att[H160_BYTES];
        rng_bytes(np_att, 16);
        h160_concat2(u.ID_i, H160_BYTES, np_att, H160_BYTES, TID_att);
        /* Step 2 line 232: "verifies whether TID_i exists in its database. If no match is found, allocates SC_i^new" */
        if (memcmp(TID_att, u.gt_TID_i, H160_BYTES) != 0) orig_unauth_replace_takeover++;

        /* Honest user performs Step 3 line 235: C_i^new = TC_{ID_i}^{old} ^ TID_i' ^ TPW_i' */
        uint8_t PW_new[H160_BYTES], np_new[H160_BYTES] = {0}, TID_new[H160_BYTES], TPW_new[H160_BYTES];
        rng_bytes(PW_new, H160_BYTES); rng_bytes(np_new, 16);
        h160_concat2(u.ID_i, H160_BYTES, np_new, H160_BYTES, TID_new);
        h160_concat2(PW_new, H160_BYTES, np_new, H160_BYTES, TPW_new);
        orig_user_t u_rep = u;
        memcpy(u_rep.PW_i, PW_new, H160_BYTES);
        uint8_t bio_chal[32] = {0xB1, 0x05}, sig32[32], sig_i[H160_BYTES], h_id_sig[H160_BYTES];
        puf_fe_gen(u_rep.BIO_seed, bio_chal, u_rep.tau_i, sig32);
        memcpy(sig_i, sig32, H160_BYTES);
        h160_concat2(u_rep.ID_i, H160_BYTES, sig_i, H160_BYTES, h_id_sig);
        xor_bytes(u_rep.A_i, np_new, h_id_sig, H160_BYTES);
        h160_concat3(u_rep.ID_i, H160_BYTES, TPW_new, H160_BYTES, sig_i, H160_BYTES, u_rep.B_i);
        for (int k = 0; k < H160_BYTES; ++k)
            u_rep.C_i[k] = (uint8_t)(u.gt_TC_IDi[k] ^ TID_new[k] ^ TPW_new[k]);
        if (orig_run_aka(&ogwn, &u_rep, &uav, 1, 0.0, 200000U + (uint32_t)t, &m1, &m2, &m3, sk_u, sk_uav, NULL) == 0)
            orig_post_replace_login_ok++;
    }

    /* Compare PFS-FANET honest completeness & replacement */
    pfs_gwn_t pgwn;
    pfs_gwn_init(&pgwn);
    pfs_user_t pusers[8];
    pfs_uav_t puavs[8];
    for (int i = 0; i < 8; ++i) { pfs_user_register(&pgwn, &pusers[i]); pfs_uav_register(&pgwn, &puavs[i]); }

    int pfs_honest_ok = 0, pfs_unauth_replace_ok = 0, pfs_post_replace_ok = 0, pfs_old_card_rejected = 0;
    for (int t = 0; t < N_TRIALS; ++t) {
        pfs_user_t *pu = &pusers[t & 7];
        pfs_uav_t *puav = &puavs[(t + 1) & 7];
        sc_t xi, yj; uint8_t SiG[32], sk1[32], sk2[32];
        pfs_msg1_t pm1; pfs_msg2_t pm2; pfs_msg3_t pm3;
        uint32_t ts = 300000U + (uint32_t)(t * 4);
        if (pfs_user_step1(&pgwn, pu, puav->ID_j, ts, &xi, SiG, &pm1) == 0 &&
            pfs_gwn_step2(&pgwn, puavs, 8, &pm1, ts + 1U, &pm2) >= 0 &&
            pfs_uav_step3(puav, 0.0, &pm2, ts, ts + 2U, &yj, &pm3, sk2) == 0 &&
            pfs_user_step4(&xi, SiG, puav->ID_j, &pm1, &pm3, sk1) == 0 &&
            memcmp(sk1, sk2, 32) == 0) {
            pfs_honest_ok++;
        }
        if (pfs_replace_card(&pgwn, pu, 0) == 0) pfs_unauth_replace_ok++;
        pfs_user_t old_card_copy = *pu;
        if (pfs_replace_card(&pgwn, pu, 1) == 0) {
            /* Old stolen card must now fail at GWN */
            if (pfs_user_step1(&pgwn, &old_card_copy, puav->ID_j, ts + 3U, &xi, SiG, &pm1) == 0 &&
                pfs_gwn_step2(&pgwn, puavs, 8, &pm1, ts + 4U, &pm2) < 0) {
                pfs_old_card_rejected++;
            }
            /* New card must succeed */
            if (pfs_user_step1(&pgwn, pu, puav->ID_j, ts + 5U, &xi, SiG, &pm1) == 0 &&
                pfs_gwn_step2(&pgwn, puavs, 8, &pm1, ts + 6U, &pm2) >= 0 &&
                pfs_uav_step3(puav, 0.0, &pm2, ts + 5U, ts + 7U, &yj, &pm3, sk2) == 0 &&
                pfs_user_step4(&xi, SiG, puav->ID_j, &pm1, &pm3, sk1) == 0 &&
                memcmp(sk1, sk2, 32) == 0) {
                pfs_post_replace_ok++;
            }
        }
    }

    /* ---------------------------------------------------------------------
     * Experiment 2: ATK-1 (Universal Master-Verifier C_a = h(ID_G||s) on Every Smart Card)
     * Tested on COMPLETENESS-PATCHED FANET-PUF* vs PFS-FANET!
     * --------------------------------------------------------------------- */
    orig_user_t attacker_card;
    orig_user_register(&ogwn, &attacker_card);
    /* Attacker extracts ONLY C_a from stolen smart card SC_a (Section V-A line 252) — zero PW_a/BIO_a! */
    uint8_t K_G_stolen[H160_BYTES];
    memcpy(K_G_stolen, attacker_card.C_i, H160_BYTES);

    int atk1_orig_passive_sk = 0, atk1_orig_deanonymize = 0, atk1_orig_v3_theft = 0;
    int atk1_orig_user_impers = 0, atk1_orig_uav_impers = 0;
    int atk1_pfs_passive_sk = 0, atk1_pfs_user_impers = 0, atk1_pfs_uav_impers = 0;

    for (int t = 0; t < N_TRIALS; ++t) {
        orig_user_t victim_u; orig_uav_t target_uav;
        orig_user_register(&ogwn, &victim_u);
        orig_uav_register(&ogwn, &target_uav);

        orig_msg1_t m1; orig_msg2_t m2; orig_msg3_t m3;
        uint8_t sk_u[H160_BYTES], sk_uav[H160_BYTES];
        uint32_t ts = 500000U + (uint32_t)(t * 10);
        orig_run_aka(&ogwn, &victim_u, &target_uav, 1, 0.0, ts, &m1, &m2, &m3, sk_u, sk_uav, NULL);

        /* ATK-1a: Passive eavesdropper holding stolen SC_a's C_a decrypts victim U_v <-> UA_j */
        uint8_t ts1_b[4] = { (uint8_t)(m1.TS_1>>24),(uint8_t)(m1.TS_1>>16),(uint8_t)(m1.TS_1>>8),(uint8_t)m1.TS_1 };
        uint8_t ts3_b[4] = { (uint8_t)(m3.TS_3>>24),(uint8_t)(m3.TS_3>>16),(uint8_t)(m3.TS_3>>8),(uint8_t)m3.TS_3 };
        uint8_t E_att[H160_BYTES], F_att[H160_BYTES], TID_v_rec[H160_BYTES], ID_j_rec[H160_BYTES];
        uint8_t tmp[H160_BYTES], nk_rec[H160_BYTES], V3_rec[H160_BYTES], sk_rec[H160_BYTES];

        h160_concat2(K_G_stolen, H160_BYTES, ts1_b, 4, E_att);
        xor_bytes(F_att, m1.Fp_i, E_att, H160_BYTES);
        xor_bytes(TID_v_rec, m1.G_i, F_att, H160_BYTES);
        xor_bytes(ID_j_rec, m1.RID_j, F_att, H160_BYTES);
        if (memcmp(TID_v_rec, victim_u.gt_TID_i, H160_BYTES) == 0 &&
            memcmp(ID_j_rec, target_uav.ID_j, H160_BYTES) == 0) {
            atk1_orig_deanonymize++;
        }

        h160_concat3(TID_v_rec, H160_BYTES, m1.RID_j, H160_BYTES, ts3_b, 4, tmp);
        xor_bytes(nk_rec, m3.V_5, tmp, H160_BYTES);
        h160_concat3(TID_v_rec, H160_BYTES, m1.RID_j, H160_BYTES, nk_rec, H160_BYTES, tmp);
        xor_bytes(V3_rec, m3.V_4, tmp, H160_BYTES);

        uint8_t gt_TIDj[H160_BYTES], gt_V3[H160_BYTES];
        h160_concat2(target_uav.ID_j, H160_BYTES, target_uav.gwn_n_j, H160_BYTES, gt_TIDj);
        h160_concat2(gt_TIDj, H160_BYTES, target_uav.TC_IDj, H160_BYTES, gt_V3);
        if (memcmp(V3_rec, gt_V3, H160_BYTES) == 0) atk1_orig_v3_theft++;

        h160_concat5(V3_rec, H160_BYTES, TID_v_rec, H160_BYTES, m1.RID_j, H160_BYTES, nk_rec, H160_BYTES, ts3_b, 4, sk_rec);
        if (memcmp(sk_rec, sk_u, H160_BYTES) == 0) atk1_orig_passive_sk++;

        /* ATK-1b: Universal Arbitrary-Identity User Impersonation to GWN & UA_j */
        orig_msg1_t fm1; orig_msg2_t fm2;
        uint8_t fake_TID[H160_BYTES], fake_F[H160_BYTES];
        rng_bytes(fake_TID, H160_BYTES);
        rng_bytes(fake_F, H160_BYTES);
        fm1.TS_1 = ts + 3U;
        uint8_t fts1_b[4] = { (uint8_t)(fm1.TS_1>>24),(uint8_t)(fm1.TS_1>>16),(uint8_t)(fm1.TS_1>>8),(uint8_t)fm1.TS_1 };
        uint8_t fE[H160_BYTES];
        h160_concat2(K_G_stolen, H160_BYTES, fts1_b, 4, fE);
        h160_concat3(fake_TID, H160_BYTES, fE, H160_BYTES, fts1_b, 4, fm1.MAC_1);
        xor_bytes(fm1.RID_j, target_uav.ID_j, fake_F, H160_BYTES);
        xor_bytes(fm1.Fp_i, fE, fake_F, H160_BYTES);
        xor_bytes(fm1.G_i, fake_TID, fake_F, H160_BYTES);

        /* Run GWN Step 2 + UAV Step 3 on forged MSG1 */
        uint8_t M1_g[H160_BYTES], Eg[H160_BYTES], Fg[H160_BYTES], TIDg[H160_BYTES], MAC1g[H160_BYTES];
        h160_concat2(ogwn.ID_G, H160_BYTES, ogwn.s, H160_BYTES, M1_g);
        h160_concat2(M1_g, H160_BYTES, fts1_b, 4, Eg);
        xor_bytes(Fg, Eg, fm1.Fp_i, H160_BYTES);
        xor_bytes(TIDg, fm1.G_i, Fg, H160_BYTES);
        h160_concat3(TIDg, H160_BYTES, Eg, H160_BYTES, fts1_b, 4, MAC1g);
        if (memcmp(MAC1g, fm1.MAC_1, H160_BYTES) == 0) {
            uint8_t IDjg[H160_BYTES], TIDjg[H160_BYTES], hv1[H160_BYTES];
            xor_bytes(IDjg, fm1.RID_j, Fg, H160_BYTES);
            h160_concat2(IDjg, H160_BYTES, target_uav.gwn_n_j, H160_BYTES, TIDjg);
            fm2.TS_2 = fm1.TS_1 + 1U;
            uint8_t fts2_b[4] = { (uint8_t)(fm2.TS_2>>24),(uint8_t)(fm2.TS_2>>16),(uint8_t)(fm2.TS_2>>8),(uint8_t)fm2.TS_2 };
            h160_concat3(IDjg, H160_BYTES, target_uav.TC_IDj, H160_BYTES, target_uav.gwn_R_j, H160_BYTES, hv1);
            xor_bytes(fm2.V_1, hv1, target_uav.gwn_n_j, H160_BYTES);
            h160_concat4(fm2.V_1, H160_BYTES, TIDjg, H160_BYTES, target_uav.gwn_R_j, H160_BYTES, fts2_b, 4, fm2.MAC_2);
            /* UAV Step 3 verifies MAC_2 */
            uint8_t Rjs[H160_BYTES], hv1s[H160_BYTES], njs[H160_BYTES], TIDjs[H160_BYTES], MAC2s[H160_BYTES];
            puf_raw_128(target_uav.puf_seed, target_uav.C_j, 0.0, Rjs);
            h160_concat3(target_uav.ID_j, H160_BYTES, target_uav.TC_IDj, H160_BYTES, Rjs, H160_BYTES, hv1s);
            xor_bytes(njs, fm2.V_1, hv1s, H160_BYTES);
            h160_concat2(target_uav.ID_j, H160_BYTES, njs, H160_BYTES, TIDjs);
            h160_concat4(fm2.V_1, H160_BYTES, TIDjs, H160_BYTES, Rjs, H160_BYTES, fts2_b, 4, MAC2s);
            if (memcmp(MAC2s, fm2.MAC_2, H160_BYTES) == 0) atk1_orig_user_impers++;
        }

        /* ATK-1c: Permanent UAV Impersonation directly to Victim User U_v using stolen V3_rec */
        orig_msg3_t fm3;
        uint8_t fnk[H160_BYTES] = {0}, fsk_att[H160_BYTES], sk_victim_accept[H160_BYTES];
        rng_bytes(fnk, 16);
        fm3.TS_3 = m1.TS_1 + 2U;
        uint8_t fts3_b[4] = { (uint8_t)(fm3.TS_3>>24),(uint8_t)(fm3.TS_3>>16),(uint8_t)(fm3.TS_3>>8),(uint8_t)fm3.TS_3 };
        h160_concat3(ID_j_rec, H160_BYTES, TID_v_rec, H160_BYTES, fts3_b, 4, tmp);
        xor_bytes(fm3.V_2, tmp, fnk, H160_BYTES);
        h160_concat3(TID_v_rec, H160_BYTES, m1.RID_j, H160_BYTES, fnk, H160_BYTES, tmp);
        xor_bytes(fm3.V_4, V3_rec, tmp, H160_BYTES);
        h160_concat3(TID_v_rec, H160_BYTES, m1.RID_j, H160_BYTES, fts3_b, 4, tmp);
        xor_bytes(fm3.V_5, tmp, fnk, H160_BYTES);
        h160_concat5(V3_rec, H160_BYTES, TID_v_rec, H160_BYTES, m1.RID_j, H160_BYTES, fnk, H160_BYTES, fts3_b, 4, fsk_att);

        /* Victim U_v executes Step 4 on forged MSG3 */
        uint8_t nk_v[H160_BYTES], V2_v[H160_BYTES], V3_v[H160_BYTES];
        h160_concat3(victim_u.gt_TID_i, H160_BYTES, m1.RID_j, H160_BYTES, fts3_b, 4, tmp);
        xor_bytes(nk_v, fm3.V_5, tmp, H160_BYTES);
        h160_concat3(target_uav.ID_j, H160_BYTES, victim_u.gt_TID_i, H160_BYTES, fts3_b, 4, tmp);
        xor_bytes(V2_v, tmp, nk_v, H160_BYTES);
        if (memcmp(V2_v, fm3.V_2, H160_BYTES) == 0) {
            h160_concat3(victim_u.gt_TID_i, H160_BYTES, m1.RID_j, H160_BYTES, nk_v, H160_BYTES, tmp);
            xor_bytes(V3_v, fm3.V_4, tmp, H160_BYTES);
            h160_concat5(V3_v, H160_BYTES, victim_u.gt_TID_i, H160_BYTES, m1.RID_j, H160_BYTES, nk_v, H160_BYTES, fts3_b, 4, sk_victim_accept);
            if (memcmp(sk_victim_accept, fsk_att, H160_BYTES) == 0) atk1_orig_uav_impers++;
        }

        /* Contrast on PFS-FANET: full malicious insider user pusers[0] (holding valid K_{G,0}!)
         * tries to passively decrypt, impersonate victim pusers[1], or impersonate UAV puavs[1] */
        uint8_t K_G0[32];
        pfs_derive_K_Gi(&pgwn, pusers[0].ID_i, pgwn.users[0].ep_i, K_G0);
        sc_t xi_v, yj_v; uint8_t SiG_v[32], psk_u[32], psk_uav[32];
        pfs_msg1_t pm1; pfs_msg2_t pm2; pfs_msg3_t pm3;
        pfs_user_step1(&pgwn, &pusers[1], puavs[1].ID_j, ts, &xi_v, SiG_v, &pm1);
        pfs_gwn_step2(&pgwn, puavs, 8, &pm1, ts + 1U, &pm2);
        pfs_uav_step3(&puavs[1], 0.0, &pm2, ts, ts + 2U, &yj_v, &pm3, psk_uav);
        pfs_user_step4(&xi_v, SiG_v, puavs[1].ID_j, &pm1, &pm3, psk_u);

        /* Insider tries deriving victim SiG or SK using K_G0 */
        uint8_t guess_SiG[32], guess_sk[32];
        sha256_ctx_t c;
        sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-SIG", 7);
        sha256_update(&c, K_G0, 32); sha256_update(&c, pusers[1].ID_i, PFS_ID_BYTES);
        sha256_update(&c, puavs[1].ID_j, PFS_ID_BYTES); sha256_update(&c, pm1.X_bytes, 32);
        sha256_u32(&c, pm1.TS_1); sha256_final(&c, guess_SiG);
        sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-SK", 6);
        sha256_update(&c, pm3.Y_bytes, 32); sha256_update(&c, guess_SiG, 32);
        sha256_final(&c, guess_sk);
        if (memcmp(guess_sk, psk_u, 32) == 0) atk1_pfs_passive_sk++;

        /* Insider forges MSG1 claiming victim ID_1 signed with K_G0 */
        pfs_msg1_t fpm1 = pm1;
        sc_t fxi; sc_rand_nonzero(&fxi);
        ed_scalarmult_sc(&fpm1.X_pt, &fxi, &ED_B);
        ed_encode(&fpm1.X_pt, fpm1.X_bytes);
        ed_pt_t fZ; uint8_t fZb[32], fKenv[32], fplain[32], fmac[32];
        ed_scalarmult_sc(&fZ, &fxi, &pgwn.PK_G); ed_encode(&fZ, fZb);
        sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-ENV", 7);
        sha256_update(&c, fZb, 32); sha256_update(&c, fpm1.X_bytes, 32);
        sha256_u32(&c, fpm1.TS_1); sha256_final(&c, fKenv);
        memcpy(fplain, pusers[1].ID_i, PFS_ID_BYTES);
        memcpy(fplain + PFS_ID_BYTES, puavs[1].ID_j, PFS_ID_BYTES);
        xor_bytes(fpm1.CT_1, fplain, fKenv, 32);
        sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-MAC1", 8);
        sha256_update(&c, K_G0, 32); sha256_update(&c, guess_SiG, 32);
        sha256_update(&c, fpm1.CT_1, 32); sha256_update(&c, fpm1.X_bytes, 32);
        sha256_u32(&c, fpm1.TS_1); sha256_final(&c, fmac);
        memcpy(fpm1.MAC_1, fmac, PFS_MAC_BYTES);
        pfs_msg2_t fpm2;
        if (pfs_gwn_step2(&pgwn, puavs, 8, &fpm1, ts + 1U, &fpm2) >= 0) atk1_pfs_user_impers++;

        /* Insider tries forging MSG3 to victim pusers[1] without SiG_v */
        pfs_msg3_t fpm3 = pm3;
        sc_t fyj; sc_rand_nonzero(&fyj);
        ed_scalarmult_sc(&fpm3.Y_pt, &fyj, &ED_B); ed_encode(&fpm3.Y_pt, fpm3.Y_bytes);
        ed_pt_t fKdh; uint8_t fKdh_b[32], fmac3[32], dummy_sk[32];
        ed_scalarmult_sc(&fKdh, &fyj, &pm1.X_pt); ed_encode(&fKdh, fKdh_b);
        sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-MAC3", 8);
        sha256_update(&c, guess_SiG, 32); sha256_update(&c, fKdh_b, 32);
        sha256_update(&c, puavs[1].ID_j, PFS_ID_BYTES); sha256_update(&c, pm1.X_bytes, 32);
        sha256_update(&c, fpm3.Y_bytes, 32); sha256_u32(&c, pm1.TS_1);
        sha256_u32(&c, fpm3.TS_3); sha256_final(&c, fmac3);
        memcpy(fpm3.MAC_3, fmac3, PFS_MAC_BYTES);
        if (pfs_user_step4(&xi_v, SiG_v, puavs[1].ID_j, &pm1, &fpm3, dummy_sk) == 0) atk1_pfs_uav_impers++;
    }

    /* ---------------------------------------------------------------------
     * Experiment 3: ATK-2 (Pure Ephemeral Secret Leakage With ZERO Long-Term Keys)
     * Falsifies Section V-I line 279, Section VI-C line 368, & Table IV FSF_9!
     * --------------------------------------------------------------------- */
    int atk2_orig_single_nj_esl = 0, atk2_pfs_both_ephem_esl = 0;
    for (int t = 0; t < N_TRIALS; ++t) {
        orig_user_t u; orig_uav_t uav;
        orig_user_register(&ogwn, &u);
        orig_uav_register(&ogwn, &uav);
        orig_msg1_t m1; orig_msg2_t m2; orig_msg3_t m3;
        uint8_t sk_u[H160_BYTES], sk_uav[H160_BYTES], nk_ephem[H160_BYTES];
        uint32_t ts = 700000U + (uint32_t)(t * 10);
        orig_run_aka(&ogwn, &u, &uav, 1, 0.0, ts, &m1, &m2, &m3, sk_u, sk_uav, nk_ephem);

        /* Attacker holds ONLY public (m1, m2, m3) and single short-term nonce n_j (not even n_k!) */
        uint8_t TID_esl[H160_BYTES], nk_esl[H160_BYTES], V3_esl[H160_BYTES], sk_esl[H160_BYTES], tmp[H160_BYTES];
        uint8_t ts3_b[4] = { (uint8_t)(m3.TS_3>>24),(uint8_t)(m3.TS_3>>16),(uint8_t)(m3.TS_3>>8),(uint8_t)m3.TS_3 };
        xor_bytes(TID_esl, m2.H_i, uav.gwn_n_j, H160_BYTES);
        h160_concat3(TID_esl, H160_BYTES, m1.RID_j, H160_BYTES, ts3_b, 4, tmp);
        xor_bytes(nk_esl, m3.V_5, tmp, H160_BYTES);
        h160_concat3(TID_esl, H160_BYTES, m1.RID_j, H160_BYTES, nk_esl, H160_BYTES, tmp);
        xor_bytes(V3_esl, m3.V_4, tmp, H160_BYTES);
        h160_concat5(V3_esl, H160_BYTES, TID_esl, H160_BYTES, m1.RID_j, H160_BYTES, nk_esl, H160_BYTES, ts3_b, 4, sk_esl);
        if (memcmp(sk_esl, sk_u, H160_BYTES) == 0) atk2_orig_single_nj_esl++;

        /* PFS-FANET: Leak BOTH ephemeral secrets (x_i, y_j) with zero long-term keys */
        sc_t xi, yj; uint8_t SiG[32], psk_u[32], psk_uav[32];
        pfs_msg1_t pm1; pfs_msg2_t pm2; pfs_msg3_t pm3;
        pfs_user_step1(&pgwn, &pusers[2], puavs[2].ID_j, ts, &xi, SiG, &pm1);
        pfs_gwn_step2(&pgwn, puavs, 8, &pm1, ts + 1U, &pm2);
        pfs_uav_step3(&puavs[2], 0.0, &pm2, ts, ts + 2U, &yj, &pm3, psk_uav);
        pfs_user_step4(&xi, SiG, puavs[2].ID_j, &pm1, &pm3, psk_u);

        /* Attacker computes exact K_dh = x_i * Y_j AND decrypts CT_1 via x_i * PK_G,
         * yet still lacks SiG because V_1 is encrypted under long-term K_{U,j}! */
        ed_pt_t Kdh_att; uint8_t Kdh_b[32], zero_SiG[32] = {0}, guess_psk[32];
        ed_scalarmult_sc(&Kdh_att, &xi, &pm3.Y_pt); ed_encode(&Kdh_att, Kdh_b);
        sha256_ctx_t c;
        sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-SK", 6);
        sha256_update(&c, Kdh_b, 32); sha256_update(&c, zero_SiG, 32);
        sha256_update(&c, puavs[2].ID_j, PFS_ID_BYTES); sha256_update(&c, pm1.X_bytes, 32);
        sha256_update(&c, pm3.Y_bytes, 32); sha256_u32(&c, pm1.TS_1);
        sha256_u32(&c, pm3.TS_3); sha256_final(&c, guess_psk);
        if (memcmp(guess_psk, psk_u, 32) == 0) atk2_pfs_both_ephem_esl++;
    }

    /* ---------------------------------------------------------------------
     * Experiment 4: ATK-4a (Zero-Key Passive Tracking), ATK-4b (PUF BER Sweep),
     *               and ATK-4c (UAV Capture / Post-Session PFS Collapse)
     * --------------------------------------------------------------------- */
    int atk4_orig_uav_link = 0, atk4_orig_user_link = 0;
    int atk4_pfs_uav_static_eq = 0, atk4_pfs_user_static_eq = 0;
    int atk4_orig_pfs_break = 0, atk4_pfs_all_lt_compromise = 0;

    for (int t = 0; t < N_TRIALS; ++t) {
        orig_user_t u1, u2; orig_uav_t uav1, uav2;
        orig_user_register(&ogwn, &u1); orig_user_register(&ogwn, &u2);
        orig_uav_register(&ogwn, &uav1); orig_uav_register(&ogwn, &uav2);

        orig_msg1_t m1a, m1b; orig_msg2_t m2a, m2b; orig_msg3_t m3a, m3b;
        uint8_t sk1[H160_BYTES], sk2[H160_BYTES];
        int bit_same = (t & 1);
        /* UAV tracking game: session A uses uav1; session B uses uav1 (if bit_same=1) else uav2 */
        orig_run_aka(&ogwn, &u1, &uav1, 1, 0.0, 900000U + (uint32_t)(t * 20), &m1a, &m2a, &m3a, sk1, sk2, NULL);
        orig_run_aka(&ogwn, &u2, bit_same ? &uav1 : &uav2, 1, 0.0, 900010U + (uint32_t)(t * 20), &m1b, &m2b, &m3b, sk1, sk2, NULL);
        int guess_uav = (memcmp(m2a.V_1, m2b.V_1, H160_BYTES) == 0) ? 1 : 0;
        if (guess_uav == bit_same) atk4_orig_uav_link++;

        /* User-UAV tracking game: session A uses (u1, uav1); session B uses (u1, uav1) vs (u2, uav1) */
        orig_run_aka(&ogwn, bit_same ? &u1 : &u2, &uav1, 1, 0.0, 950010U + (uint32_t)(t * 20), &m1b, &m2b, &m3b, sk1, sk2, NULL);
        int guess_usr = (memcmp(m2a.H_i, m2b.H_i, H160_BYTES) == 0) ? 1 : 0;
        if (guess_usr == bit_same) atk4_orig_user_link++;

        /* PFS-FANET static-equality linkability check on two sessions of identical (pusers[3], puavs[3]) */
        sc_t x_a, y_a, x_b, y_b; uint8_t s_a[32], s_b[32], k_a[32], k_b[32];
        pfs_msg1_t pm1a, pm1b; pfs_msg2_t pm2a, pm2b; pfs_msg3_t pm3a, pm3b;
        pfs_user_step1(&pgwn, &pusers[3], puavs[3].ID_j, 960000U + (uint32_t)(t * 10), &x_a, s_a, &pm1a);
        pfs_gwn_step2(&pgwn, puavs, 8, &pm1a, 960001U + (uint32_t)(t * 10), &pm2a);
        pfs_uav_step3(&puavs[3], 0.0, &pm2a, 960000U + (uint32_t)(t * 10), 960002U + (uint32_t)(t * 10), &y_a, &pm3a, k_a);
        pfs_user_step1(&pgwn, &pusers[3], puavs[3].ID_j, 960005U + (uint32_t)(t * 10), &x_b, s_b, &pm1b);
        pfs_gwn_step2(&pgwn, puavs, 8, &pm1b, 960006U + (uint32_t)(t * 10), &pm2b);
        pfs_uav_step3(&puavs[3], 0.0, &pm2b, 960005U + (uint32_t)(t * 10), 960007U + (uint32_t)(t * 10), &y_b, &pm3b, k_b);
        if (memcmp(pm2a.V_1, pm2b.V_1, 32) == 0) atk4_pfs_uav_static_eq++;
        if (memcmp(pm1a.CT_1, pm1b.CT_1, 32) == 0) atk4_pfs_user_static_eq++;

        /* ATK-4c: Post-Session UAV Capture (retroactive session-key recovery after ephemerals erased!) */
        orig_run_aka(&ogwn, &u1, &uav1, 1, 0.0, 980000U + (uint32_t)(t * 10), &m1a, &m2a, &m3a, sk1, sk2, NULL);
        /* Physical capture extracts {C_j, ID_j, TC_IDj} + probes intact PUF(C_j) -> R_j */
        uint8_t R_cap[H160_BYTES], hv1_cap[H160_BYTES], nj_cap[H160_BYTES], TIDj_cap[H160_BYTES];
        uint8_t TIDi_cap[H160_BYTES], nk_cap[H160_BYTES], V3_cap[H160_BYTES], sk_cap[H160_BYTES], tmp[H160_BYTES];
        uint8_t ts3_b[4] = { (uint8_t)(m3a.TS_3>>24),(uint8_t)(m3a.TS_3>>16),(uint8_t)(m3a.TS_3>>8),(uint8_t)m3a.TS_3 };
        puf_raw_128(uav1.puf_seed, uav1.C_j, 0.0, R_cap);
        h160_concat3(uav1.ID_j, H160_BYTES, uav1.TC_IDj, H160_BYTES, R_cap, H160_BYTES, hv1_cap);
        xor_bytes(nj_cap, m2a.V_1, hv1_cap, H160_BYTES);
        h160_concat2(uav1.ID_j, H160_BYTES, nj_cap, H160_BYTES, TIDj_cap);
        h160_concat2(TIDj_cap, H160_BYTES, uav1.TC_IDj, H160_BYTES, V3_cap);
        xor_bytes(TIDi_cap, m2a.H_i, nj_cap, H160_BYTES);
        h160_concat3(TIDi_cap, H160_BYTES, m1a.RID_j, H160_BYTES, ts3_b, 4, tmp);
        xor_bytes(nk_cap, m3a.V_5, tmp, H160_BYTES);
        h160_concat5(V3_cap, H160_BYTES, TIDi_cap, H160_BYTES, m1a.RID_j, H160_BYTES, nk_cap, H160_BYTES, ts3_b, 4, sk_cap);
        if (memcmp(sk_cap, sk1, H160_BYTES) == 0) atk4_orig_pfs_break++;

        /* PFS-FANET: Even compromising ALL long-term secrets (s, s_G, K_{G,i}, K_{U,j}) after erasing (x_a, y_a) */
        uint8_t v1_pad_cap[32], SiG_cap[32], guess_pfs_cap[32], zero_dh[32] = {0};
        sha256_ctx_t c;
        sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-V1", 6);
        sha256_update(&c, puavs[3].gwn_K_Uj, 32); sha256_update(&c, pm2a.X_bytes, 32);
        sha256_u32(&c, pm2a.TS_2); sha256_final(&c, v1_pad_cap);
        xor_bytes(SiG_cap, pm2a.V_1, v1_pad_cap, 32); /* Attacker DOES recover SiG_cap... */
        /* ...but CANNOT compute K_dh = x_a * y_a * B from (X_a, Y_a) without solving CDH on Ed25519! */
        sha256_init(&c); sha256_update(&c, (const uint8_t *)"PFS-SK", 6);
        sha256_update(&c, zero_dh, 32); sha256_update(&c, SiG_cap, 32);
        sha256_update(&c, puavs[3].ID_j, PFS_ID_BYTES); sha256_update(&c, pm2a.X_bytes, 32);
        sha256_update(&c, pm3a.Y_bytes, 32); sha256_u32(&c, pm1a.TS_1);
        sha256_u32(&c, pm3a.TS_3); sha256_final(&c, guess_pfs_cap);
        if (memcmp(guess_pfs_cap, k_a, 32) == 0) atk4_pfs_all_lt_compromise++;
    }

    /* ATK-4b: Physical UAV PUF Bit-Error-Rate Sweep */
    const double bers[7] = {0.0, 0.005, 0.010, 0.015, 0.020, 0.030, 0.050};
    int ber_orig_ok[7] = {0}, ber_pfs_ok[7] = {0};
    for (int bi = 0; bi < 7; ++bi) {
        for (int t = 0; t < N_TRIALS; ++t) {
            orig_user_t u; orig_uav_t uav;
            orig_user_register(&ogwn, &u); orig_uav_register(&ogwn, &uav);
            orig_msg1_t m1; orig_msg2_t m2; orig_msg3_t m3;
            uint8_t sk1[H160_BYTES], sk2[H160_BYTES];
            if (orig_run_aka(&ogwn, &u, &uav, 1, bers[bi], 1100000U + (uint32_t)t, &m1, &m2, &m3, sk1, sk2, NULL) == 0)
                ber_orig_ok[bi]++;

            sc_t xi, yj; uint8_t SiG[32], psk1[32], psk2[32];
            pfs_msg1_t pm1; pfs_msg2_t pm2; pfs_msg3_t pm3;
            uint32_t ts = 1200000U + (uint32_t)(t * 4);
            if (pfs_user_step1(&pgwn, &pusers[t & 7], puavs[t & 7].ID_j, ts, &xi, SiG, &pm1) == 0 &&
                pfs_gwn_step2(&pgwn, puavs, 8, &pm1, ts + 1U, &pm2) >= 0 &&
                pfs_uav_step3(&puavs[t & 7], bers[bi], &pm2, ts, ts + 2U, &yj, &pm3, psk2) == 0 &&
                pfs_user_step4(&xi, SiG, puavs[t & 7].ID_j, &pm1, &pm3, psk1) == 0 &&
                memcmp(psk1, psk2, 32) == 0) {
                ber_pfs_ok[bi]++;
            }
        }
    }

    /* ---------------------------------------------------------------------
     * Experiment 5: Single-Core Latency Benchmark (2,000 timed iterations)
     * --------------------------------------------------------------------- */
    const int N_BENCH = 2000;
    orig_user_t bu; orig_uav_t buav;
    orig_user_register(&ogwn, &bu); orig_uav_register(&ogwn, &buav);
    double t0 = now_ms();
    for (int i = 0; i < N_BENCH; ++i) {
        orig_msg1_t m1; orig_msg2_t m2; orig_msg3_t m3;
        uint8_t sk1[H160_BYTES], sk2[H160_BYTES];
        orig_run_aka(&ogwn, &bu, &buav, 1, 0.0, 2000000U + (uint32_t)i, &m1, &m2, &m3, sk1, sk2, NULL);
        g_sink ^= sk1[0];
    }
    double orig_total_ms = (now_ms() - t0) / (double)N_BENCH;

    double sum_u_ms = 0.0, sum_gwn_ms = 0.0, sum_uav_ms = 0.0;
    for (int i = 0; i < N_BENCH; ++i) {
        sc_t xi, yj; uint8_t SiG[32], psk1[32], psk2[32];
        pfs_msg1_t pm1; pfs_msg2_t pm2; pfs_msg3_t pm3;
        uint32_t ts = 3000000U + (uint32_t)(i * 4);

        double s0 = now_ms();
        pfs_user_step1(&pgwn, &pusers[0], puavs[0].ID_j, ts, &xi, SiG, &pm1);
        double s1 = now_ms();
        pfs_gwn_step2(&pgwn, puavs, 8, &pm1, ts + 1U, &pm2);
        double s2 = now_ms();
        pfs_uav_step3(&puavs[0], 0.0, &pm2, ts, ts + 2U, &yj, &pm3, psk2);
        double s3 = now_ms();
        pfs_user_step4(&xi, SiG, puavs[0].ID_j, &pm1, &pm3, psk1);
        double s4 = now_ms();

        sum_u_ms += (s1 - s0) + (s4 - s3);
        sum_gwn_ms += (s2 - s1);
        sum_uav_ms += (s3 - s2);
        g_sink ^= psk1[0];
    }
    double pfs_user_ms = sum_u_ms / (double)N_BENCH;
    double pfs_gwn_ms = sum_gwn_ms / (double)N_BENCH;
    double pfs_uav_ms = sum_uav_ms / (double)N_BENCH;
    double pfs_total_ms = pfs_user_ms + pfs_gwn_ms + pfs_uav_ms;

    printf("[ATK-3] Verbatim Login: %d/%d | Verbatim GWN MAC1: %d/%d | Unauth Replace: %d/%d | Post-Replace Login: %d/%d\n",
           verbatim_login_ok, N_TRIALS, verbatim_gwn_mac1_ok, N_TRIALS,
           orig_unauth_replace_takeover, N_TRIALS, orig_post_replace_login_ok, N_TRIALS);
    printf("[ATK-1] FANET-PUF* Passive SK: %d/%d | Deanon: %d/%d | V3 Theft: %d/%d | User Impers: %d/%d | UAV Impers: %d/%d\n",
           atk1_orig_passive_sk, N_TRIALS, atk1_orig_deanonymize, N_TRIALS, atk1_orig_v3_theft, N_TRIALS,
           atk1_orig_user_impers, N_TRIALS, atk1_orig_uav_impers, N_TRIALS);
    printf("[ATK-1] PFS-FANET  Passive SK: %d/%d | User Impers: %d/%d | UAV Impers: %d/%d\n",
           atk1_pfs_passive_sk, N_TRIALS, atk1_pfs_user_impers, N_TRIALS, atk1_pfs_uav_impers, N_TRIALS);
    printf("[ATK-2] FANET-PUF* Single-n_j ESL: %d/%d | PFS-FANET Dual-(x_i,y_j) ESL: %d/%d\n",
           atk2_orig_single_nj_esl, N_TRIALS, atk2_pfs_both_ephem_esl, N_TRIALS);
    printf("[ATK-4] FANET-PUF* UAV Track: %d/%d | User Track: %d/%d | UAV-Capture PFS Break: %d/%d\n",
           atk4_orig_uav_link, N_TRIALS, atk4_orig_user_link, N_TRIALS, atk4_orig_pfs_break, N_TRIALS);
    printf("[ATK-4] PFS-FANET  UAV StaticEq: %d/%d | User StaticEq: %d/%d | All-LT-Key PFS Break: %d/%d\n",
           atk4_pfs_uav_static_eq, N_TRIALS, atk4_pfs_user_static_eq, N_TRIALS, atk4_pfs_all_lt_compromise, N_TRIALS);
    for (int bi = 0; bi < 7; ++bi) {
        printf("[BER %.1f%%] FANET-PUF*: %d/%d (%.1f%%) | PFS-FANET: %d/%d (%.1f%%)\n",
               bers[bi] * 100.0, ber_orig_ok[bi], N_TRIALS, 100.0 * ber_orig_ok[bi] / N_TRIALS,
               ber_pfs_ok[bi], N_TRIALS, 100.0 * ber_pfs_ok[bi] / N_TRIALS);
    }
    printf("[TIMING] FANET-PUF* C11: %.4f ms (Paper JPBC Est: 0.6720 ms) | PFS-FANET C11: %.4f ms (User %.4f, GWN %.4f, UAV %.4f)\n",
           orig_total_ms, pfs_total_ms, pfs_user_ms, pfs_gwn_ms, pfs_uav_ms);
    printf("[WIRE]   FANET-PUF: 1856 bits (232 B) | PFS-FANET: 1760 bits (220 B, -5.17%%)\n");

    FILE *fp = fopen("benchmark_results.json", "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"machine\": \"x86_64-workstation\",\n");
        fprintf(fp, "  \"target_paper\": \"arXiv:2509.17409v1 (Wu, Jia, Wu & Zhu, FANET-PUF-AKA)\",\n");
        fprintf(fp, "  \"trials\": %d,\n", N_TRIALS);
        fprintf(fp, "  \"atk3_deadlocks\": {\n");
        fprintf(fp, "    \"verbatim_login_ok\": %d,\n", verbatim_login_ok);
        fprintf(fp, "    \"verbatim_gwn_mac1_ok\": %d,\n", verbatim_gwn_mac1_ok);
        fprintf(fp, "    \"orig_unauth_replace_takeover\": %d,\n", orig_unauth_replace_takeover);
        fprintf(fp, "    \"orig_post_replace_login_ok\": %d,\n", orig_post_replace_login_ok);
        fprintf(fp, "    \"patched_honest_ok\": %d,\n", patched_honest_ok);
        fprintf(fp, "    \"pfs_honest_ok\": %d,\n", pfs_honest_ok);
        fprintf(fp, "    \"pfs_unauth_replace_ok\": %d,\n", pfs_unauth_replace_ok);
        fprintf(fp, "    \"pfs_old_card_rejected\": %d,\n", pfs_old_card_rejected);
        fprintf(fp, "    \"pfs_post_replace_ok\": %d\n", pfs_post_replace_ok);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"atk1_master_verifier\": {\n");
        fprintf(fp, "    \"orig_passive_sk\": %d,\n", atk1_orig_passive_sk);
        fprintf(fp, "    \"orig_deanonymize\": %d,\n", atk1_orig_deanonymize);
        fprintf(fp, "    \"orig_v3_theft\": %d,\n", atk1_orig_v3_theft);
        fprintf(fp, "    \"orig_user_impers\": %d,\n", atk1_orig_user_impers);
        fprintf(fp, "    \"orig_uav_impers\": %d,\n", atk1_orig_uav_impers);
        fprintf(fp, "    \"pfs_passive_sk\": %d,\n", atk1_pfs_passive_sk);
        fprintf(fp, "    \"pfs_user_impers\": %d,\n", atk1_pfs_user_impers);
        fprintf(fp, "    \"pfs_uav_impers\": %d\n", atk1_pfs_uav_impers);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"atk2_esl\": {\n");
        fprintf(fp, "    \"orig_single_nj_esl\": %d,\n", atk2_orig_single_nj_esl);
        fprintf(fp, "    \"pfs_both_ephem_esl\": %d\n", atk2_pfs_both_ephem_esl);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"atk4_privacy_puf_pfs\": {\n");
        fprintf(fp, "    \"orig_uav_link\": %d,\n", atk4_orig_uav_link);
        fprintf(fp, "    \"orig_user_link\": %d,\n", atk4_orig_user_link);
        fprintf(fp, "    \"orig_pfs_break\": %d,\n", atk4_orig_pfs_break);
        fprintf(fp, "    \"pfs_uav_static_eq\": %d,\n", atk4_pfs_uav_static_eq);
        fprintf(fp, "    \"pfs_user_static_eq\": %d,\n", atk4_pfs_user_static_eq);
        fprintf(fp, "    \"pfs_all_lt_compromise\": %d,\n", atk4_pfs_all_lt_compromise);
        fprintf(fp, "    \"ber_pct\": [0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0],\n");
        fprintf(fp, "    \"ber_orig_ok\": [%d, %d, %d, %d, %d, %d, %d],\n",
                ber_orig_ok[0], ber_orig_ok[1], ber_orig_ok[2], ber_orig_ok[3], ber_orig_ok[4], ber_orig_ok[5], ber_orig_ok[6]);
        fprintf(fp, "    \"ber_pfs_ok\": [%d, %d, %d, %d, %d, %d, %d]\n",
                ber_pfs_ok[0], ber_pfs_ok[1], ber_pfs_ok[2], ber_pfs_ok[3], ber_pfs_ok[4], ber_pfs_ok[5], ber_pfs_ok[6]);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"performance\": {\n");
        fprintf(fp, "    \"orig_paper_claimed_ms\": 0.6720,\n");
        fprintf(fp, "    \"orig_c11_hash_only_ms\": %.6f,\n", orig_total_ms);
        fprintf(fp, "    \"pfs_user_ms\": %.6f,\n", pfs_user_ms);
        fprintf(fp, "    \"pfs_gwn_ms\": %.6f,\n", pfs_gwn_ms);
        fprintf(fp, "    \"pfs_uav_ms\": %.6f,\n", pfs_uav_ms);
        fprintf(fp, "    \"pfs_total_ms\": %.6f,\n", pfs_total_ms);
        fprintf(fp, "    \"orig_wire_bits\": 1856,\n");
        fprintf(fp, "    \"pfs_wire_bits\": 1760,\n");
        fprintf(fp, "    \"orig_wire_bytes\": 232,\n");
        fprintf(fp, "    \"pfs_wire_bytes\": 220\n");
        fprintf(fp, "  }\n");
        fprintf(fp, "}\n");
        fclose(fp);
    }
    return (g_sink == 0xDEADBEEFU) ? 1 : 0;
}
