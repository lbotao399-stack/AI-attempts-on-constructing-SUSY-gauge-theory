// Integer checks of shifted mesh endpoint constants and sheet-vs-pole scales.
console.log((()=>{
let mesh=0, isolated=0, scales=0;
for(let N=12n;N<=1024n;N+=6n){
 const J=N/2n;
 // (32/9) N^-2 [64 sum_j j + 16 sum_j 1/j], use harmonic <= J.
 const num=32n*(64n*J*(J+1n)/2n+16n*J), den=9n*N*N;
 if(num>=40n*den)throw Error("charged high endpoint shell bound");
 // neutral bound <= 16*(4+8/N), two endpoints, shifted z allowance (8/7)^2.
 const normSqNum=2n*16n*(4n*N+8n)*64n, normSqDen=49n*N;
 if(normSqNum>=400n*normSqDen)throw Error("endpoint shift bound");
 mesh++;
}
for(let d=55n;d<=100n;d++){
 // C*=20, a<=1/d, Wilson g>=1-a, 20/(2(d-1))<1/4.
 if(40n>=d-1n) throw Error("isolated block");
 isolated++;
}
for(let q=2n;q<=100n;q++){
 // N=q^2, sparse sheet k<=N²: k/N⁴ ≤1/N²; historical scale kappa/N=1/q³.
 const N=q*q,k=N*N;
 if(k*q*q*q>=N**4n)throw Error("split scale");
 scales++;
}
return {mesh,isolated,scales};
})());
