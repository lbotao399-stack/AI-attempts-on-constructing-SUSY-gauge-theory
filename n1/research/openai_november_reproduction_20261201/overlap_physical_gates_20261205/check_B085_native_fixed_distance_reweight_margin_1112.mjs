// Exact endpoint sign-margin arithmetic. Not a physical integral.
let n=0;
function check(x){if(!x)throw Error("check "+n);n++}
const abs=x=>x<0n?-x:x;
for(let a=0n;a<=12n;a++)for(let c=0n;c<=12n;c++)
for(let m=1n;m<=7n;m++)for(let M=m;M<=12n;M++)
for(let q=m;q<=M;q++)for(let r=m;r<=M;r++){
 const F=a-c,A=a+c,X=q*a-r*c;
 check(abs(2n*X-(m+M)*F)<=(M-m)*A);
 if((M+m)*F>(M-m)*A)check(X>0n);
 if((M+m)*F<-(M-m)*A)check(X<0n);
 const Xmin=m*a-M*c;
 check(2n*Xmin===(m+M)*F-(M-m)*A);
 check((m+M)**2n>=4n*m*M);
}
console.log(n+" exact reweight margin and endpoint-sharpness assertions");