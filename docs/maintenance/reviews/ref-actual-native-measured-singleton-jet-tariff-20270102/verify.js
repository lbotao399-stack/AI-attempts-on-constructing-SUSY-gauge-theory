// Integer diagnostics of linear marked low/high budget and true support union.
let n=0;function eq(a,b){if(a!==b)throw Error(a+' != '+b);n++}
function le(a,b){if(a>b)throw Error(a+' > '+b);n++}
for(let h=0;h<8;h++)for(let A=0;A<12;A++)for(let B=0;B<12;B++)for(let m=0;m<32;m++){
// Fixed 5 equally weighted actual samples; mask m selects high subset.
// A is narrow envelope; B is genuine high price. No product of events.
let q=0,s=0;for(let i=0;i<5;i++){if((m>>i)&1){q++;s+=B}else{s+=A}}le(s,5*A+q*B);
for(let b=0;b<=h;b++)le(b*b*A,h*h*A); // native b² relative if b/h <=1.
if(!m)eq(s,5*A)
}
for(let K=0;K<32;K++)for(let X=0;X<32;X++)for(let Y=0;Y<32;Y++){let U=K|X|Y;eq(U&K,K);eq(U&X,X);eq(U&Y,Y)}
console.log(n+' checks passed')