// Exact BigInt rational replay of nested disk reduction and derivative series.
const f=n=>{let q=1n;for(let j=2;j<=n;++j)q*=BigInt(j);return q};
const p=(n,k)=>BigInt(n)**BigInt(k);
const eq=([a,b],[c,d])=>{if(a*d!==b*c)throw Error([a,b,c,d].join(' '));};
const mul=([a,b],[c,d])=>[a*c,b*d];
const rise=(n,k)=>f(n+k-1)/f(n-1);
const even=n=>f(2*n)/(p(2,n)*f(n));
const choose=(n,k)=>f(n)/(f(n-k)*f(k));
let cells=0, affine=0, derivatives=0;
for(let a=0;a<=8;a++)for(let b=0;b<=8;b++)for(let c=0;c<=8;c++)for(let d=0;d<=8;d++){
 // angular S1 beta; y projection S2 beta; x projection S3 beta.
 let cyc=[even(c)*even(d),p(2,c+d)*f(c+d)];
 let y=[even(b)*p(2,c+d)*f(c+d),even(b+c+d+1)];
 let x=[even(a)*even(b+c+d+1),p(2,a+b+c+d)*f(a+b+c+d+1)];
 eq(mul(mul(cyc,y),x),[even(a)*even(b)*even(c)*even(d),p(2,a+b+c+d)*f(a+b+c+d+1)]);cells++;
}
for(let m=0;m<=12;m++)for(let n=0;n<=24;n++){
 // 1/(4^(n+m) n! (n+m+1)!) and its next-term recurrence.
 let den=p(4,n+m)*f(n)*f(n+m+1);
 eq([1n,den*4n*BigInt(n+1)*BigInt(n+m+2)],[1n,p(4,n+m+1)*f(n+1)*f(n+m+2)]);derivatives++;
}
for(let n=0;n<=20;n++)for(let a=-6;a<=6;a++)for(let b=-6;b<=6;b++){
 let rhs=0n;for(let j=0;j<=n;j++)rhs+=choose(n,j)*p(a,n-j)*p(b,j);
 if(rhs!==p(a+b,n))throw Error('affine');affine++;
}
console.log({cells,affine,derivatives});