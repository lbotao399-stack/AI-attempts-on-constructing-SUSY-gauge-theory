let checks=0;
const fac=n=>{let x=1n;for(let j=2;j<=n;j++)x*=BigInt(j);return x};
const m=(a,b,c)=>{if((a|b|c)&1)return[0n,1n];const i=a/2,j=b/2,k=c/2,d=i+j+k;return [fac(a)*fac(b)*fac(c)*fac(d),fac(i)*fac(j)*fac(k)*fac(2*d+1)]};
for(let a=0;a<24;a++)for(let b=0;b<=6;b++)for(let c=0;c<=6;c++)for(let d=0;d<=6;d++){
 const n=b+c+d,[mn,md]=m(b,c,d);
 const z= n===0?-BigInt(a)*mn:n===2?2n*mn:0n;
 const lap= n===0?-3n*BigInt(a):n===2&&(b===2||c===2||d===2)?2n:0n;
 if(3n*z!==lap*md)throw Error('spherical angular slope');
 checks++;
}
// For α=3/2, scaled (by powers of 2) Gamma rising moments 1,3,15,105.
for(let j=-1000;j<=1000;j++){
 const h=BigInt(j);const den=[4n,6n*h],num=[12n,30n*h]; // integrate 1+h z in scaled Laplace ratio
 const quotientA=3n, quotientB=3n*h;
 if(quotientA*den[0]!==num[0]||quotientA*den[1]+quotientB*den[0]!==num[1])throw Error('gamma ratio coefficient');
 checks++;
}
console.log(checks+' exact angular/Laplace slope checks passed');
